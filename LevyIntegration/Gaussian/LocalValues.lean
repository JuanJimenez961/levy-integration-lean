module

public import LevyIntegration.Gaussian.Local

@[expose] public section

/-! # Characterization by the stopped Gaussian integrals

At finite path energy the Daniell value is exactly the random variable
which agrees with every stopped square-integrable value on the
corresponding event. The same description applies after convolution.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

/-- Local values agree with the ordinary L² integral on each energy event. -/
structure LocalIntegral (W : ξ.GaussianWhite) (H : Field d Ω) (I : Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  finite : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞
  agrees : ∀ n : ℕ, ∀ J, W.Integral ((stopRegion H n).indicator H) J →
    ∀ᵐ ω ∂P, pathEnergy H ω ≤ n → I ω = J ω

theorem LocalIntegral.unique (hi : W.LocalIntegral H I) (hj : W.LocalIntegral H J) :
    I =ᵐ[P] J := by
  have hp := hi.predictable
  choose K hk using fun n => W.exists_integral ((predictable_stopRegion hp n).indicator hp)
    (stopped_energy hp hi.finite n)
  filter_upwards [hi.finite,ae_all_iff.mpr fun n => hi.agrees n _ (hk n),
    ae_all_iff.mpr fun n => hj.agrees n _ (hk n)] with ω h ha hb
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
  exact (ha n hn.le).trans (hb n hn.le).symm

theorem LocalIntegral.stabilizes (hi : W.LocalIntegral H I)
    {K : ℕ → Ω → ℝ} (hk : ∀ n, W.Integral ((stopRegion H n).indicator H) (K n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, K n ω = I ω := by
  filter_upwards [hi.finite,ae_all_iff.mpr fun n => hi.agrees n _ (hk n)] with ω h hn
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt h
  filter_upwards [eventually_ge_atTop m] with n hmn
  exact (hn n (hm.le.trans (Nat.cast_le.mpr hmn))).symm

theorem Integral.localIntegral (hi : W.Integral H I) : W.LocalIntegral H I := by
  refine ⟨hi.1,?_,fun n J hj => hi.stopped_eq hi.1 n hj⟩
  exact (ae_lt_top (measurable_pathEnergy hi.1) hi.energy).mono fun _ h => h.ne

theorem local_of_extension (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) (hi : W.rule.Extension H I) :
    W.LocalIntegral H I := by
  let _ := ξ.isProbability
  obtain ⟨S,hs,hb,ht⟩ := ξ.simple_approximation hp
  choose K hk using fun n => W.exists_integral (hs n).1 (hs n).finite_energy
  obtain ⟨hm,X,hx⟩ := W.local_approximation hp he hs hb ht hk
  have hu : W.rule.Extension H X := by
    refine ⟨S,K,hs,hk,?_,hx⟩
    simpa only [fun n => W.rule.outerMean_eq (hp.sub (hs n).1)] using hm
  have hv := hx.congr_right (hu.unique hi hp)
  refine ⟨hp,he,?_⟩
  intro n J hj
  have hr := predictable_stopRegion hp n
  choose Y hy using fun j => W.exists_integral (hr.indicator (hs j).1)
    (indicator_energy (hs j).finite_energy)
  have hlim : TendstoInMeasure P Y atTop J := by
    refine dominated_probability hj.1 hj.energy hy hj ?_ ?_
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
  obtain ⟨a,ha,hae⟩ := hv.exists_seq_tendsto_ae
  obtain ⟨b,hb',hbe⟩ := (hlim.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hae,hbe,ae_all_iff.mpr fun j => (hk j).stopped_eq hp n (hy j)]
    with ω hω hω' heq
  intro hn
  exact tendsto_nhds_unique_of_eventuallyEq (hω.comp hb'.tendsto_atTop) hω'
    (Eventually.of_forall fun i => heq (a (b i)) hn)

theorem LocalIntegral.extension (hi : W.LocalIntegral H I) : W.rule.Extension H I := by
  obtain ⟨X,hx⟩ := W.extension_of_finite_pathEnergy hi.predictable hi.finite
  have he := (W.local_of_extension hi.predictable hi.finite hx).unique hi
  obtain ⟨S,K,hs,hk,hm,ht⟩ := hx
  exact ⟨S,K,hs,hk,hm,ht.congr_right he⟩

theorem extension_iff_local (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) :
    W.rule.Extension H I ↔ W.LocalIntegral H I :=
  ⟨W.local_of_extension hp he,LocalIntegral.extension⟩

variable {κ : Space d → ℝ}

/-- The energy condition is on the transformed field. -/
structure LocalColoredIntegral (W : ξ.GaussianWhite) (κ : Space d → ℝ)
    (H : Field d Ω) (I : Ω → ℝ) : Prop where
  kernel : Measurable κ
  predictable : ξ.Predictable H
  convolution : Convolvable κ H P
  value : W.LocalIntegral (color κ H) I

theorem exists_local_colored (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) (he : ∀ᵐ ω ∂P, pathEnergy (color κ H) ω ≠ ∞) :
    ∃ I, W.LocalColoredIntegral κ H I := by
  obtain ⟨I,hi⟩ := W.extension_of_finite_pathEnergy (hp.color hk) he
  exact ⟨I,hk,hp,hc,W.local_of_extension (hp.color hk) he hi⟩

theorem LocalColoredIntegral.unique (hi : W.LocalColoredIntegral κ H I)
    (hj : W.LocalColoredIntegral κ H J) : I =ᵐ[P] J := hi.value.unique hj.value

theorem LocalColoredIntegral.extension (hi : W.LocalColoredIntegral κ H I) :
    W.rule.Extension (color κ H) I := hi.value.extension

theorem ColoredIntegral.localColoredIntegral (hi : W.ColoredIntegral κ H I) :
    W.LocalColoredIntegral κ H I :=
  ⟨hi.1.kernel,hi.1.predictable,hi.1.convolution,((W.colored_iff hi.1).mp hi).localIntegral⟩

theorem LocalColoredIntegral.coloredIntegral (hi : W.LocalColoredIntegral κ H I)
    (he : fieldEnergy (color κ H) P ≠ ∞) : W.ColoredIntegral κ H I :=
  ⟨⟨hi.kernel,hi.predictable,hi.convolution,he⟩,hi.extension⟩

end LevyIntegration.Noise.GaussianWhite
