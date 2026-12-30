module

public import LevyIntegration.Gaussian.Process
import all LevyIntegration.Variance.Martingale

@[expose] public section

/-! # Gaussian martingales and their integrated covariances

An increment masked by an event known at its left endpoint is itself
an integral. Pairing two such identities with endpoint values proves
the compensated product identity, including the off-diagonal case.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

theorem IsProcess.integral (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P)
    (t : ℝ≥0) : W.Integral (upTo t H) (X t) :=
  (W.extension_iff (hx.predictable.upTo t) (he t)).mp (hx.value t).extension

theorem IsProcess.masked_increment (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[ξ.F s] A) :
    W.Integral ((Prod.snd ⁻¹' A).indicator (upTo t H - upTo s H)) (A.indicator (X t - X s)) := by
  refine ((hx.integral he t).sub (hx.integral he s)).pullout ha ?_ ?_
  · intro z hz
    simp [upTo,indicator,hz,hz.trans (show (s:ℝ) ≤ t from hst)]
  let S := {z : ST d × Ω | ((s:ℝ) < z.1.1 ∧ z.1.1 ≤ (t:ℝ)) ∧ z.2 ∈ A}
  have h : (Prod.snd ⁻¹' A).indicator (upTo t H - upTo s H) = S.indicator H := by
    funext z
    have hst' : (s:ℝ) ≤ t := hst
    have hs := s.coe_nonneg
    simp only [upTo,S,Pi.sub_apply,indicator,mem_preimage,mem_ofPred_eq]
    split_ifs <;> grind
  rw [h]
  exact predictable_test hx.predictable ha t

theorem IsProcess.martingale (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P) :
    Martingale X ξ.F P := by
  let _ := ξ.isProbability
  have hi (t) : Integrable (X t) P := (hx.integral he t).memLp.integrable (by norm_num)
  refine ⟨hx.adapted.stronglyAdapted,fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hx.adapted s).aestronglyMeasurable
  intro A ha _
  have h := (hx.masked_increment he hst ha).mean_zero
  rw [integral_indicator (ξ.F.le _ _ ha),
    show X t - X s = fun ω => X t ω - X s ω from rfl,
    integral_sub (hi t).integrableOn (hi s).integrableOn,sub_eq_zero] at h
  exact h.symm

/-- Integrated product of two predictable fields up to the given time. -/
def bracket (H G : Field d Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ y, upTo t H (y,ω) * upTo t G (y,ω) ∂base d

theorem bracket_adapted (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    Adapted ξ.F (bracket H G) := by
  intro t
  have hu := hp.measurable_upTo t
  have hv := hg.measurable_upTo t
  let : MeasurableSpace Ω := ξ.F t
  exact (hu.mul hv).stronglyMeasurable.integral_prod_left'.measurable

theorem bracket_integrable (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallySquareIntegrable H P) (hf : LocallySquareIntegrable G P) (t : ℝ≥0) :
    Integrable (bracket H G t) P := by
  let _ := ξ.isProbability
  exact ((he.memLp_two hp t).integrable_mul (hf.memLp_two hg t)).integral_prod_right

private theorem setIntegral_bracket (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallySquareIntegrable H P) (hf : LocallySquareIntegrable G P)
    {A : Set Ω} (ha : MeasurableSet A) (t : ℝ≥0) :
    (∫ ω in A, bracket H G t ω ∂P) =
      ∫ z, (Prod.snd ⁻¹' A).indicator (fun z => upTo t H z * upTo t G z) z ∂(base d).prod P := by
  let _ := ξ.isProbability
  have hi : Integrable (fun z => upTo t H z * upTo t G z) ((base d).prod P) :=
    (he.memLp_two hp t).integrable_mul (hf.memLp_two hg t)
  rw [integral_prod_symm _ (hi.indicator (ha.preimage measurable_snd)),← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : ω ∈ A <;> simp [indicator,bracket,h]

theorem IsProcess.setIntegral_product (hx : W.IsProcess H X) (hy : W.IsProcess G Y)
    (he : LocallySquareIntegrable H P) (hf : LocallySquareIntegrable G P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[ξ.F s] A) :
    (∫ ω in A, X t ω * Y t ω ∂P) - (∫ ω in A, X s ω * Y s ω ∂P) =
      (∫ ω in A, bracket H G t ω ∂P) - (∫ ω in A, bracket H G s ω ∂P) := by
  let _ := ξ.isProbability
  have hm := ξ.F.le s A ha
  have hb : MeasurableSet ((Prod.snd : ST d × Ω → Ω) ⁻¹' A) := hm.preimage measurable_snd
  have hxy t : Integrable (fun ω => X t ω * Y t ω) P := (hx.integral he t).memLp.integrable_mul (hy.integral hf t).memLp
  have hg t : Integrable (fun z => upTo t H z * upTo t G z) ((base d).prod P) :=
    (he.memLp_two hx.predictable t).integrable_mul (hf.memLp_two hy.predictable t)
  have u := hx.masked_increment he hst ha
  have v := hy.masked_increment hf hst ha
  have hu := (fieldEnergy_ne_top_iff u.1.measurable).mp u.energy
  have hv := (fieldEnergy_ne_top_iff v.1.measurable).mp v.energy
  have hc := congrArg₂ (· + ·) (u.covariance (hy.integral hf t)) (v.covariance (hx.integral he s))
  erw [← integral_add (u.memLp.integrable_mul (hy.integral hf t).memLp)
        (v.memLp.integrable_mul (hx.integral he s).memLp),
      ← integral_add (hu.integrable_mul (hf.memLp_two hy.predictable t))
        (hv.integrable_mul (he.memLp_two hx.predictable s))] at hc
  rw [← integral_sub (hxy t).integrableOn (hxy s).integrableOn,← integral_indicator hm,
      setIntegral_bracket hx.predictable hy.predictable he hf hm,
      setIntegral_bracket hx.predictable hy.predictable he hf hm,
      ← integral_sub ((hg t).indicator hb) ((hg s).indicator hb)]
  refine Eq.trans ?_ (Eq.trans hc ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    by_cases h : ω ∈ A <;> simp [h]
    ring
  · apply integral_congr_ae
    filter_upwards with z
    by_cases h : z ∈ Prod.snd ⁻¹' A
    · simp only [Pi.mul_apply,indicator_of_mem h,Pi.sub_apply]
      ring
    simp only [Pi.mul_apply,indicator_of_notMem h,zero_mul,zero_add,sub_zero]

/-- The product of two Gaussian integral processes, compensated by the
integrated product of their integrands, is a martingale. -/
theorem IsProcess.product_martingale (hx : W.IsProcess H X) (hy : W.IsProcess G Y)
    (he : LocallySquareIntegrable H P) (hf : LocallySquareIntegrable G P) :
    Martingale (fun t ω => X t ω * Y t ω - bracket H G t ω) ξ.F P := by
  let _ := ξ.isProbability
  have hi t : Integrable (fun ω => X t ω * Y t ω) P := (hx.integral he t).memLp.integrable_mul (hy.integral hf t).memLp
  have hv := bracket_integrable hx.predictable hy.predictable he hf
  have ha : StronglyAdapted ξ.F (fun t ω => X t ω * Y t ω - bracket H G t ω) :=
    fun t => (((hx.adapted t).mul (hy.adapted t)).sub
      (bracket_adapted hx.predictable hy.predictable t)).stronglyMeasurable
  refine ⟨ha, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s)
    ((hi t).sub (hv t)) (fun _ _ _ => ((hi s).sub (hv s)).integrableOn)
    ?_ (ha s).aestronglyMeasurable
  intro A hA _
  rw [integral_sub (hi s).integrableOn (hv s).integrableOn,
    integral_sub (hi t).integrableOn (hv t).integrableOn]
  linarith only [hx.setIntegral_product hy he hf hst hA]

theorem IsProcess.square_martingale (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P) :
    Martingale (fun t ω => X t ω ^ 2 - bracket H H t ω) ξ.F P := by
  simpa only [sq] using hx.product_martingale hx he he

end LevyIntegration.Noise.GaussianWhite
