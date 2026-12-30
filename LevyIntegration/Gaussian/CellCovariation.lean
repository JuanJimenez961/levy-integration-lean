module

public import LevyIntegration.Gaussian.CellLimit

@[expose] public section

/-! # Gaussian covariation on a finite window

For two square-integrable predictable fields, the sum of products of
their cell integrals converges in L¹ and in probability to their random
space-time inner product. The partitions need not be nested.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

private theorem l1_of_setIntegrals {F : ℕ → Ω → ℝ} (hi : ∀ j, Integrable (F j) P)
    (h : ∀ A : ℕ → Set Ω, (∀ j, MeasurableSet (A j)) →
      Tendsto (fun j => ∫ ω in A j, F j ω ∂P) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, |F j ω| ∂P) atTop (𝓝 0) := by
  let A := fun j => {ω | 0 ≤ (hi j).aemeasurable.mk (F j) ω}
  have ha j : MeasurableSet (A j) :=
    measurableSet_le measurable_const (hi j).aemeasurable.measurable_mk
  have hl := ((h A ha).const_mul 2).sub (h (fun _ => univ) (fun _ => MeasurableSet.univ))
  rw [mul_zero,sub_zero] at hl
  refine hl.congr (fun j => ?_)
  rw [setIntegral_univ,← integral_indicator (ha j),← integral_const_mul,
    ← integral_sub (((hi j).indicator (ha j)).const_mul _) (hi j)]
  apply integral_congr_ae
  filter_upwards [(hi j).aemeasurable.ae_eq_mk] with ω hω
  by_cases h : ω ∈ A j
  · rw [indicator_of_mem h,abs_of_nonneg (show 0 ≤ F j ω from hω.symm ▸ h)]
    ring
  · have hn : F j ω < 0 := lt_of_not_ge (fun hp => h (hp.trans_eq hω))
    rw [indicator_of_notMem h,abs_of_neg hn,mul_zero,zero_sub]

private theorem covariance_on_event {A : Set Ω} (ha : MeasurableSet A)
    (hi : Integrable (fun z => H z * G z) ((base d).prod P)) [IsProbabilityMeasure P] :
    (∫ z in Prod.snd ⁻¹' A, H z * G z ∂(base d).prod P) =
      ∫ ω in A, (∫ y, H (y,ω) * G (y,ω) ∂base d) ∂P := by
  have hm : MeasurableSet ((Prod.snd : ST d × Ω → Ω) ⁻¹' A) := ha.preimage measurable_snd
  rw [← integral_indicator hm,integral_prod_symm _ (hi.indicator hm),← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : ω ∈ A <;> simp [indicator,h]

variable {D : Set (ST d)} {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hH : W.Integral H I) (hG : W.Integral G J)
    (hD : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → H z = 0)
    (hD' : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → G z = 0)
    {X Y : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i))
    (hy : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator G) (Y j i))

include hH hG hx hy in
private theorem covariation_integrable (j : ℕ) :
    Integrable (fun ω => (∑ i, X j i ω * Y j i ω) -
      (∫ z, H (z,ω) * G (z,ω) ∂base d)) P := by
  let _ := ξ.isProbability
  have hh := (fieldEnergy_ne_top_iff hH.1.measurable).mp hH.energy
  have hg := (fieldEnergy_ne_top_iff hG.1.measurable).mp hG.energy
  exact (integrable_finsetSum _ (fun i _ =>
    (hx j i).memLp.integrable_mul (hy j i).memLp)).sub (hh.integrable_mul hg).integral_prod_right

include hf hd hc hH hG hD hD' hx hy

/-- Covariation of two square-integrable predictable Gaussian integrals. -/
theorem cell_covariation_L1 :
    Tendsto (fun j => ∫ ω, |(∑ i, X j i ω * Y j i ω) -
      (∫ z, H (z,ω) * G (z,ω) ∂base d)| ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  refine l1_of_setIntegrals (covariation_integrable C hH hG hx hy) ?_
  intro A ha
  have hh := (fieldEnergy_ne_top_iff hH.1.measurable).mp hH.energy
  have hg := (fieldEnergy_ne_top_iff hG.1.measurable).mp hG.energy
  have hmul : Integrable (fun z => H z * G z) ((base d).prod P) := hh.integrable_mul hg
  obtain ⟨_,x,hex,_⟩ := hH
  obtain ⟨_,y,hey,_⟩ := hG
  have hsx : Cell.Supported D x := by
    filter_upwards [hex,hD] with z hz h
    exact fun hn => hz.symm.trans (h hn)
  have hsy : Cell.Supported D y := by
    filter_upwards [hey,hD'] with z hz h
    exact fun hn => hz.symm.trans (h hn)
  refine (Cell.limit W C hf hd hc ha hsx hsy).congr (fun j => ?_)
  have hi i : Integrable (fun ω => X j i ω * Y j i ω) P :=
    (hx j i).memLp.integrable_mul (hy j i).memLp
  have hsum : Integrable (fun ω => ∑ i, X j i ω * Y j i ω) P :=
    integrable_finsetSum _ fun i _ => hi i
  rw [Cell.err,Cell.masked_inner,integral_sub hsum.integrableOn hmul.integral_prod_right.integrableOn,
    ← covariance_on_event (ha j) hmul,integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cell.masked_inner]
    have h₁ : W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H)
        (W.op (Cell.restrict ((C j).meas i) x)) :=
      ⟨(hx j i).1,_,hex.indicator.trans (Cell.restrict_apply _ x).symm,EventuallyEq.rfl⟩
    have h₂ : W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator G)
        (W.op (Cell.restrict ((C j).meas i) y)) :=
      ⟨(hy j i).1,_,hey.indicator.trans (Cell.restrict_apply _ y).symm,EventuallyEq.rfl⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((hx j i).unique h₁),
      ae_restrict_of_ae ((hy j i).unique h₂)] with ω hu hv
    rw [hu,hv]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hex,ae_restrict_of_ae hey] with z hz hw
    rw [hz,hw]

theorem cell_covariation_inMeasure :
    TendstoInMeasure P (fun j ω => ∑ i, X j i ω * Y j i ω) atTop
      (fun ω => ∫ z, H (z,ω) * G (z,ω) ∂base d) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (cell_covariation_L1 C hf hd hc hH hG hD hD' hx hy)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr (fun j => ?_)
  have hi := covariation_integrable C hH hG hx hy j
  refine Eq.trans ?_ (eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable).symm
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp only [Function.comp_apply,Real.norm_eq_abs]

end LevyIntegration.Noise.GaussianWhite
