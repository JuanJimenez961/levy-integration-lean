module

public import LevyIntegration.Necessity

@[expose] public section

/-!
# Daniell integration on a fixed exhaustion

Cutting a finite-support test down to an increasing sequence of windows
preserves domination and gives convergence in probability of the integrals.
Consequently the window tests and all finite-support tests yield the same
Daniell mean. The same restrictions can be imposed on the approximants
defining the integral.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H F : Field d Ω} {I : Ω → ℝ} {W : ℕ → Set (ST d)}

/-- An increasing exhaustion of space-time by deterministic windows. -/
structure WindowExhaustion (W : ℕ → Set (ST d)) : Prop where
  meas : ∀ n, MeasurableSet (W n)
  finite : ∀ n, base d (W n) ≠ ∞
  mono : Monotone W
  cover : ⋃ n, W n = univ

namespace Noise

def InWindow (W : ℕ → Set (ST d)) (F : Field d Ω) : Prop :=
  ∃ n, ∀ z : ST d × Ω, z.1 ∉ W n → F z = 0

def WindowValue (ξ : Noise d P) (W : ℕ → Set (ST d)) (F : Field d Ω) (I : Ω → ℝ) : Prop :=
  ξ.SimpleValue F I ∧ InWindow W F

def windowMean (ξ : Noise d P) (W : ℕ → Set (ST d)) (H : Field d Ω) : ℝ≥0∞ :=
  ⨆ (F : Field d Ω) (_ : ∀ z, |F z| ≤ |H z|)
    (I : Ω → ℝ) (_ : ξ.WindowValue W F I), ∫⁻ ω, min 1 ‖I ω‖ₑ ∂P

private def cut (W : ℕ → Set (ST d)) (n : ℕ) (F : Field d Ω) : Field d Ω :=
  (Prod.fst ⁻¹' W n).indicator F

omit [MeasurableSpace Ω] in
private theorem cut_support (W : ℕ → Set (ST d)) (n : ℕ) (F : Field d Ω) :
    InWindow W (cut W n F) :=
  ⟨n, fun z hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' W n from hz) F⟩

omit [MeasurableSpace Ω] in
private theorem cut_eventually (hW : WindowExhaustion W) (z : ST d × Ω) :
    ∀ᶠ n : ℕ in atTop, ∀ F, cut W n F z = F z := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, W i by rw [hW.cover]; exact mem_univ _)
  filter_upwards [eventually_ge_atTop i] with n hn
  exact fun F => indicator_of_mem (show z ∈ Prod.fst ⁻¹' W n from hW.mono hn hi) F

private theorem window_approx (hW : WindowExhaustion W) (hH : ξ.Predictable H) :
    ∃ S : ℕ → Field d Ω, (∀ j, ξ.SimpleField (S j)) ∧ (∀ j, InWindow W (S j)) ∧
      (∀ j z, |S j z| ≤ |H z|) ∧ (∀ j z, |H z - S j z| ≤ |H z|) ∧
      (∀ z, Tendsto (fun j => S j z) atTop (𝓝 (H z))) := by
  obtain ⟨S,hS,hb,he,ht⟩ := ξ.simple_dominated hH
  refine ⟨fun j => cut W j (S j), fun j => (hS j).cell (hW.meas j),
    fun j => cut_support _ _ _, ?_, ?_, ?_⟩
  · intro j z
    by_cases hz : z ∈ Prod.fst ⁻¹' W j
    · simpa only [cut,indicator_of_mem hz] using hb j z
    · simp [cut,indicator_of_notMem hz]
  · intro j z
    by_cases hz : z ∈ Prod.fst ⁻¹' W j
    · simpa only [cut,indicator_of_mem hz] using he j z
    · simp [cut,indicator_of_notMem hz]
  · intro z
    apply (ht z).congr'
    filter_upwards [cut_eventually hW z] with j hj using (hj (S j)).symm

private theorem approx_limit {S : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hs : ∀ j, ξ.SimpleField (S j)) (hk : ∀ j, ξ.IsIntegral (S j) (K j))
    (he : ∀ j z, |H z - S j z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun j => S j z) atTop (𝓝 (H z))) :
    TendstoInMeasure P K atTop I := by
  have hz : ∀ z, Tendsto (fun j => H z - S j z) atTop (𝓝 0) := fun z => by
    simpa using (tendsto_const_nhds (x := H z)).sub (ht z)
  have hd := dominated_limit hH hi.1 (fun j => hH.sub (hs j).1)
    (fun j => ξ.linear hH (hs j).1 hi (hk j)) he hz
  rw [tendstoInMeasure_iff_norm] at hd ⊢
  intro ε hε
  simpa only [Pi.sub_apply, sub_zero, norm_sub_rev (I _) (K _ _)] using hd ε hε

/-- No predictability assumption is needed on the envelope. -/
theorem windowMean_eq (hW : WindowExhaustion W) (ξ : Noise d P) (H : Field d Ω) :
    ξ.windowMean W H = ξ.daniellMean H := by
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun hb => iSup_le fun J => iSup_le fun hj => ?_
    obtain ⟨hF,hi⟩ := simple_value_iff.mp hj.1
    exact integral_mean_le hF hb hi
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hb =>
    iSup_le fun J => iSup_le fun hi => ?_
  obtain ⟨S,hS,hw,hs,he,ht⟩ := window_approx hW hF.1
  choose K hm hk using fun j => integral_exists_measurable (hS j).1 (hS j).admissible
  obtain ⟨φ,_,hφ⟩ := (approx_limit hF.1 hi hS hk he ht).exists_seq_tendsto_ae
  let Y := fun j ω => min 1 ‖K (φ j) ω‖ₑ
  have hY : ∀ j, AEMeasurable (Y j) P := fun j => aemeasurable_const.min (hm _).eNorm
  calc
    _ = ∫⁻ ω, liminf (fun j => Y j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hφ] with ω hω
      exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Y j ω ∂P) atTop := lintegral_liminf_le' hY
    _ ≤ ξ.windowMean W H := by
      refine liminf_le_of_frequently_le (Frequently.of_forall fun j => ?_)
      have hv : ξ.WindowValue W (S (φ j)) (K (φ j)) :=
        ⟨simple_value_iff.mpr ⟨hS _, hk _⟩,hw _⟩
      exact le_iSup_of_le (S (φ j)) (le_iSup_of_le (fun z => (hs (φ j) z).trans (hb z))
        (le_iSup_of_le (K (φ j)) (le_iSup_of_le hv le_rfl)))

/-- Allowed majorants for the outer mean using window-supported tests. -/
def WindowFromBelow (ξ : Noise d P) (W : ℕ → Set (ST d)) (K : Field d Ω) : Prop :=
  (∀ z, 0 ≤ K z) ∧ ∀ z, IsLUB {r : ℝ | ∃ F, ξ.SimpleField F ∧ InWindow W F ∧
    (∀ w, 0 ≤ F w) ∧ (∀ w, F w ≤ K w) ∧ F z = r} (K z)

/-- At a fixed point a minorant can be replaced by its restriction to
one window containing the point. -/
theorem window_fromBelow_iff (hW : WindowExhaustion W) {K : Field d Ω} :
    ξ.WindowFromBelow W K ↔ ξ.FromBelow K := by
  unfold WindowFromBelow FromBelow
  refine and_congr_right fun hK => forall_congr' fun z => ?_
  suffices he : {r : ℝ | ∃ F, ξ.SimpleField F ∧ InWindow W F ∧
        (∀ w, 0 ≤ F w) ∧ (∀ w, F w ≤ K w) ∧ F z = r} =
      {r : ℝ | ∃ F, ξ.SimpleField F ∧ (∀ w, 0 ≤ F w) ∧ (∀ w, F w ≤ K w) ∧ F z = r} by
    rw [he]
  ext r
  constructor
  · rintro ⟨F,hF,_,h0,hb,hz⟩
    exact ⟨F,hF,h0,hb,hz⟩
  · rintro ⟨F,hF,h0,hb,rfl⟩
    obtain ⟨j,hj⟩ := (cut_eventually hW z).exists
    refine ⟨cut W j F, hF.cell (hW.meas j),cut_support W j F, ?_, ?_, hj F⟩
    · intro w
      unfold cut indicator
      split
      · exact h0 w
      · exact le_rfl
    · intro w
      unfold cut indicator
      split
      · exact hb w
      · exact hK w

/-- The envelope K is nonnegative, so the absolute value in windowMean
does not affect the supremum. -/
def windowOuterMean (ξ : Noise d P) (W : ℕ → Set (ST d)) (H : Field d Ω) : ℝ≥0∞ :=
  ⨅ (K : Field d Ω) (_ : ξ.WindowFromBelow W K) (_ : ∀ z, |H z| ≤ K z),
    ξ.windowMean W K

theorem windowOuterMean_eq (hW : WindowExhaustion W) (ξ : Noise d P) (H : Field d Ω) :
    ξ.windowOuterMean W H = ξ.outerMean H := by
  have htest (K : Field d Ω) (hK : ξ.FromBelow K) :
      ξ.windowMean W K = ξ.simpleMean K := by
    rw [windowMean_eq hW]
    apply le_antisymm
    · refine iSup_le fun F => iSup_le fun hF => iSup_le fun hb =>
        iSup_le fun J => iSup_le fun hi => ?_
      exact le_iSup_of_le F
        (le_iSup_of_le (fun z => (hb z).trans_eq (abs_of_nonneg (hK.1 z)))
          (le_iSup_of_le J (le_iSup_of_le (simple_value_iff.mpr ⟨hF,hi⟩) le_rfl)))
    · refine iSup_le fun F => iSup_le fun hb => iSup_le fun J => iSup_le fun hj => ?_
      obtain ⟨hF,hi⟩ := simple_value_iff.mp hj
      exact integral_mean_le hF (fun z => (hb z).trans (le_abs_self _)) hi
  unfold windowOuterMean outerMean
  simp_rw [window_fromBelow_iff hW]
  exact iInf_congr fun K => iInf_congr fun hK => iInf_congr fun _ => htest K hK

def WindowIntegrable (ξ : Noise d P) (W : ℕ → Set (ST d)) (H : Field d Ω) : Prop :=
  ∃ S : ℕ → Field d Ω, (∀ j, ξ.SimpleField (S j) ∧ InWindow W (S j)) ∧
    Tendsto (fun j => ξ.windowOuterMean W (H - S j)) atTop (𝓝 0)

def WindowExtension (ξ : Noise d P) (W : ℕ → Set (ST d)) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ (S : ℕ → Field d Ω) (K : ℕ → Ω → ℝ), (∀ j, ξ.WindowValue W (S j) (K j)) ∧
    Tendsto (fun j => ξ.windowOuterMean W (H - S j)) atTop (𝓝 0) ∧
    TendstoInMeasure P K atTop I


private theorem test_distance_le [IsProbabilityMeasure P] (J : Ω → ℝ) (δ : ℝ≥0∞) :
    (∫⁻ ω, min 1 ‖J ω‖ₑ ∂P) ≤ δ + P {ω | δ ≤ ‖J ω‖ₑ} := by
  let A := {ω | δ ≤ ‖J ω‖ₑ}
  calc
    _ ≤ ∫⁻ ω, δ + A.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact (min_le_left _ _).trans le_add_self
      · rw [indicator_of_notMem h,add_zero]
        exact (min_le_right _ _).trans (le_of_not_ge h)
    _ ≤ δ + P A := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add le_rfl ((lintegral_indicator_const_le A 1).trans_eq (one_mul _))

/-- A dominated error going to zero pointwise also tends to zero
in Daniell mean. Test an excess over a fixed threshold at each index. -/
theorem dominated_mean_limit {G : ℕ → Field d Ω} (hH : ξ.Predictable H)
    (ha : ξ.admissible H) (hb : ∀ j z, |G j z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun j => G j z) atTop (𝓝 0)) :
    Tendsto (fun j => ξ.daniellMean (G j)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases he : ε = ∞
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hex (j : ℕ) : ∃ F : Field d Ω, ∃ J : Ω → ℝ, ξ.SimpleField F ∧
      (∀ z, |F z| ≤ |G j z|) ∧ ξ.IsIntegral F J ∧
      (ε < ξ.daniellMean (G j) → ε < ∫⁻ ω, min 1 ‖J ω‖ₑ ∂P) := by
    by_cases h : ε < ξ.daniellMean (G j)
    · simp only [daniellMean,lt_iSup_iff] at h
      obtain ⟨F,hF,hdom,J,hJ,hgt⟩ := h
      exact ⟨F,J,hF,hdom,hJ,fun _ => hgt⟩
    · exact ⟨0,0,ξ.simpleField_zero,fun z => by simp,ξ.isIntegral_zero,fun h' => (h h').elim⟩
  choose F J hF hf hj hgt using hex
  have hl := dominated_limit hH ha (fun j => (hF j).1) hj
    (fun j z => (hf j z).trans (hb j z))
    (fun z => squeeze_zero_norm (fun j => hf j z) (by simpa using (ht z).abs))
  rw [tendstoInMeasure_iff_eNorm] at hl
  simp only [sub_zero] at hl
  have hδ := ENNReal.half_pos hε.ne'
  have hδ' : ε / 2 ≠ ∞ := ENNReal.div_ne_top he (by norm_num)
  filter_upwards [(hl _ hδ hδ').eventually_le_const hδ] with j hj'
  exact le_of_not_gt fun hx => (hgt j hx).not_ge ((test_distance_le (J j) _).trans
    ((add_le_add le_rfl hj').trans_eq (ENNReal.add_halves _)))

theorem window_extension_iff (hW : WindowExhaustion W) (hH : ξ.Predictable H) :
    ξ.WindowExtension W H I ↔ ξ.Extension H I := by
  constructor
  · rintro ⟨S,K,hs,hm,ht⟩
    simp_rw [windowOuterMean_eq hW] at hm
    exact ⟨S,K,fun j => (hs j).1,hm,ht⟩
  · intro hi
    have hi' := (extension_iff_integral hH).mp hi
    obtain ⟨S,hS,hw,_,he,ht⟩ := window_approx hW hH
    choose K hk using fun j => ξ.simple_exists (S j) (hS j)
    refine ⟨S,K,fun j => ⟨simple_value_iff.mpr ⟨hS j,hk j⟩,hw j⟩, ?_,
      approx_limit hH hi' hS hk he ht⟩
    have houter := fun j => outerMean_eq (hH.sub (hS j).1)
    simp_rw [windowOuterMean_eq hW, houter]
    refine dominated_mean_limit hH hi'.1 he (fun z => ?_)
    simpa using (tendsto_const_nhds (x := H z)).sub (ht z)

theorem window_integrable_iff (hW : WindowExhaustion W) (hH : ξ.Predictable H) :
    ξ.WindowIntegrable W H ↔ ξ.DaniellIntegrable H := by
  constructor
  · rintro ⟨S,hs,hm⟩
    simp_rw [windowOuterMean_eq hW] at hm
    exact ⟨S,fun j => (hs j).1,hm⟩
  · intro hi
    obtain ⟨_,hI⟩ := extension_exists hH (hi.admissible hH)
    obtain ⟨S,_,hs,hm,_⟩ := (window_extension_iff hW hH).mpr hI
    exact ⟨S,fun j => ⟨(simple_value_iff.mp (hs j).1).1,(hs j).2⟩,hm⟩

end Noise
end LevyIntegration
