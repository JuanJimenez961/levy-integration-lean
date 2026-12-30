module

public import LevyIntegration.Gaussian.Locality
public import LevyIntegration.Patch

@[expose] public section

/-! # Gaussian Daniell integration under almost surely finite energy

The integral exists for every predictable field of almost surely finite
space-time energy. Its expectation need not be finite. The construction
patches the square-integrable stopped limits and controls the full
simple-test supremum by the stopped L² norm and an exit probability.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

/-- Uniform control of all dominated simple tests, with a separate budget field. -/
theorem mean_le_stopped (W : ξ.GaussianWhite) (hp : ξ.Predictable H) (n : ℕ)
    (G : Field d Ω) :
    W.rule.mean G ≤ P {ω | (n:ℝ≥0∞) < pathEnergy H ω} +
      eLpNorm ((stopRegion H n).indicator G) 2 ((base d).prod P) := by
  let _ := ξ.isProbability
  let A := {ω | (n:ℝ≥0∞) < pathEnergy H ω}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (measurable_pathEnergy hp)
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun X => iSup_le fun hx => ?_
  change W.Integral F X at hx
  have hf := (predictable_stopRegion hp n).indicator hs.1
  obtain ⟨J,hj⟩ := W.exists_integral hf (indicator_energy hs.finite_energy)
  calc
    _ ≤ ∫⁻ ω, A.indicator (fun _ => (1:ℝ≥0∞)) ω + ‖J ω‖ₑ ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hx.stopped_eq hp n hj] with ω h
      by_cases ha : ω ∈ A
      · rw [indicator_of_mem ha]
        exact (min_le_left _ _).trans le_self_add
      · rw [indicator_of_notMem ha,zero_add,h (le_of_not_gt ha)]
        exact min_le_right _ _
    _ = P A + eLpNorm J 1 P := by
      rw [lintegral_add_left (measurable_const.indicator hm),lintegral_indicator_const hm,
        one_mul,eLpNorm_one_eq_lintegral_eNorm hj.memLp.aestronglyMeasurable]
    _ ≤ P A + eLpNorm J 2 P := add_le_add le_rfl
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    _ ≤ _ := by
      rw [hj.isometry]
      apply add_le_add le_rfl
      apply eLpNorm_mono_ae hf.measurable.aestronglyMeasurable
      exact ae_of_all _ fun z => by
        by_cases hz : z ∈ stopRegion H n
        · rw [indicator_of_mem hz,indicator_of_mem hz]
          exact hb z
        · simp [hz]

/-- Errors dominated by a fixed field of almost surely finite energy
converge in the Gaussian Daniell mean when they converge pointwise. -/
theorem local_mean_limit (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞)
    {U : ℕ → Field d Ω} (hu : ∀ j, ξ.Predictable (U j))
    (hb : ∀ j z, |U j z| ≤ |H z|) (ht : ∀ z, Tendsto (fun j => U j z) atTop (𝓝 0)) :
    Tendsto (fun j => W.rule.mean (U j)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let A := fun n : ℕ => {ω | (n:ℝ≥0∞) < pathEnergy H ω}
  have hm n : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (measurable_pathEnergy hp)
  have ha : Antitone A := by
    intro i j h ω hω
    exact lt_of_le_of_lt (show (i:ℝ≥0∞) ≤ j from Nat.cast_le.mpr h)
      (show (j:ℝ≥0∞) < pathEnergy H ω from hω)
  have hz : P (⋂ n, A n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp he)
    intro ω h hf
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hf
    exact hn.not_ge (show (n:ℝ≥0∞) < pathEnergy H ω from mem_iInter.mp h n).le
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [hz] at hlim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  have hr := predictable_stopRegion hp n
  have hd : Tendsto (fun j => eLpNorm ((stopRegion H n).indicator (U j)) 2
      ((base d).prod P)) atTop (𝓝 0) := by
    refine dominated_norm (hr.indicator hp) (stopped_energy hp he n)
      (fun j => hr.indicator (hu j)) ?_ ?_
    · intro j z
      by_cases h : z ∈ stopRegion H n
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact hb j z
      · simp [h]
    · intro z
      by_cases h : z ∈ stopRegion H n
      · simpa only [indicator_of_mem h] using ht z
      · simp [h]
  have hc := hd.const_add (P (A n))
  rw [add_zero] at hc
  filter_upwards [hc.eventually_lt_const hn] with j hj
  exact (W.mean_le_stopped hp n _).trans hj.le

/-- Every dominated simple approximation works. The sequence of random
variables converges even when the full field is outside expected L². -/
theorem local_approximation (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞)
    {S : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hs : ∀ n, ξ.SimpleField (S n))
    (hb : ∀ n z, |H z - S n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => S n z) atTop (𝓝 (H z)))
    (hk : ∀ n, W.Integral (S n) (K n)) :
    Tendsto (fun n => W.rule.mean (H - S n)) atTop (𝓝 0) ∧
    ∃ X, TendstoInMeasure P K atTop X := by
  let _ := ξ.isProbability
  refine ⟨W.local_mean_limit hp he (fun n => hp.sub (hs n).1) hb (fun z => ?_),?_⟩
  · simpa only [Pi.sub_apply,sub_self] using (tendsto_const_nhds (x := H z)).sub (ht z)
  let A := fun n : ℕ => {ω | pathEnergy H ω ≤ n}
  have hm n : MeasurableSet (A n) :=
    measurableSet_le (measurable_pathEnergy hp) measurable_const
  have hc : ∀ᵐ ω ∂P, ∃ n, ω ∈ A n := by
    filter_upwards [he] with ω h
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
    exact ⟨n,hn.le⟩
  have hl (n) : ∃ X, TendstoInMeasure (P.restrict (A n)) K atTop X := by
    have hr := predictable_stopRegion hp n
    have h2 := stopped_energy hp he n
    obtain ⟨X,hx⟩ := W.exists_integral (hr.indicator hp) h2
    choose J hj using fun j => W.exists_integral (hr.indicator (hs j).1)
      (indicator_energy (hs j).finite_energy)
    have hv : TendstoInMeasure P J atTop X := by
      refine dominated_probability (hr.indicator hp) h2 hj hx ?_ ?_
      · intro j z
        by_cases h : z ∈ stopRegion H n
        · simp only [indicator_of_mem h]
          exact hb j z
        · simp [h]
      · intro z
        by_cases h : z ∈ stopRegion H n
        · simp only [indicator_of_mem h]
          exact ht z
        · simp [h]
    have hu : TendstoInMeasure (P.restrict (A n)) J atTop X := by
      intro ε hε
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv ε hε)
        (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
    have hjk j : K j =ᵐ[P.restrict (A n)] J j :=
      (ae_restrict_iff' (hm n)).mpr ((hk j).stopped_eq hp n (hj j))
    exact ⟨X,hu.congr (fun j => (hjk j).symm) (EventuallyEq.refl _ _)⟩
  obtain ⟨X,_,hx⟩ := patch_limit hm hc
    (fun n => (hk n).memLp.aestronglyMeasurable.aemeasurable) hl
  exact ⟨X,hx⟩

/-- Almost surely finite energy suffices for the white Gaussian Daniell extension. -/
theorem extension_of_finite_pathEnergy (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) :
    ∃ I, W.rule.Extension H I := by
  obtain ⟨S,hs,hb,ht⟩ := ξ.simple_approximation hp
  choose K hk using fun n => W.exists_integral (hs n).1 (hs n).finite_energy
  obtain ⟨hm,I,hI⟩ := W.local_approximation hp he hs hb ht hk
  refine ⟨I,S,K,hs,hk,?_,hI⟩
  simpa only [fun n => W.rule.outerMean_eq (hp.sub (hs n).1)] using hm

/-- The corresponding colored extension requires path energy only after
spatial convolution. -/
theorem colored_extension_of_finite_pathEnergy (W : ξ.GaussianWhite)
    {κ : Space d → ℝ} (hk : Measurable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) (he : ∀ᵐ ω ∂P, pathEnergy (color κ H) ω ≠ ∞) :
    ∃ I, Convolvable κ H P ∧ W.rule.Extension (color κ H) I := by
  obtain ⟨I,hi⟩ := W.extension_of_finite_pathEnergy (hp.color hk) he
  exact ⟨I,hc,hi⟩

end LevyIntegration.Noise.GaussianWhite
