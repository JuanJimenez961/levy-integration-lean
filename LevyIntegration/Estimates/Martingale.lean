module

public import LevyIntegration.Estimates.Isometry
public import LevyIntegration.Calculus.Increments
import all LevyIntegration.Gaussian.Martingale

@[expose] public section

/-! # Predictable covariance and mixed martingales -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem IsProcess.masked_increment (hx : B.IsProcess H X)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[ξ.F s] A) :
    B.IsIntegral ((Prod.snd ⁻¹' A).indicator (upTo t H - upTo s H)) (A.indicator (X t - X s)) := by
  have h := B.laws.increment hx.value hst ((measurable_const (a := (1:ℝ))).indicator ha)
  have he : (intervalWeight d s t (A.indicator (fun _ => (1:ℝ))) * H) =
      (Prod.snd ⁻¹' A).indicator (upTo t H - upTo s H) := by
    funext z
    rw [intervalWeight_mul hst]
    by_cases hz : z.2 ∈ A <;> simp [hz]
  have he' : A.indicator (fun _ => (1:ℝ)) * (X t - X s) = A.indicator (X t - X s) := by
    funext ω
    by_cases hz : ω ∈ A <;> simp [hz]
  rwa [he,he'] at h

theorem IsProcess.memLp (hx : B.IsProcess H X) (hw : ξ.White) (he : LocallySquareIntegrable H P)
    (t : ℝ≥0) : MemLp (X t) 2 P := (hx.value t).memLp hw (he t)

theorem IsProcess.martingale (hx : B.IsProcess H X) (hw : ξ.White)
    (he : LocallySquareIntegrable H P) : Martingale X ξ.F P := by
  have := ξ.isProbability
  obtain ⟨U,V,hu,hv,_,h⟩ := hx.components
  have hf : LocallySquareIntegrable (B.σ • H) P := by
    intro t
    apply (fieldEnergy_ne_top_iff ((hx.predictable.smul B.σ).upTo t).measurable).mpr
    rw [upTo_smul]
    exact (he.memLp_two hx.predictable t).const_smul _
  rw [h]
  exact (hw.martingale hx.predictable he hu).add (hv.martingale hf)

/-- Predictable bracket of centered finite-variance mixed integrals.
This includes both the compensator of the jump products and the continuous bracket. -/
def predictableBracket (B : ξ.MixedBasis) (H G : Field d Ω) (t : ℝ≥0) (ω : Ω) :=
  B.varianceRate * bracket H G t ω

private theorem masked_energy (hp : ξ.Predictable H) (he : LocallySquareIntegrable H P)
    {s t : ℝ≥0} {A : Set Ω} (ha : MeasurableSet A) :
    fieldEnergy ((Prod.snd ⁻¹' A).indicator (upTo t H - upTo s H)) P ≠ ∞ := by
  have := ξ.isProbability
  rw [fieldEnergy_ne_top_iff (((hp.upTo t).sub (hp.upTo s)).measurable.indicator
    (ha.preimage measurable_snd))]
  exact ((he.memLp_two hp t).sub (he.memLp_two hp s)).indicator
    (ha.preimage measurable_snd).nullMeasurableSet

theorem IsProcess.setIntegral_product (hx : B.IsProcess H X) (hy : B.IsProcess G Y) (hw : ξ.White)
    (he : LocallySquareIntegrable H P) (hf : LocallySquareIntegrable G P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[ξ.F s] A) :
    (∫ ω in A, X t ω * Y t ω ∂P) - (∫ ω in A, X s ω * Y s ω ∂P) =
      B.varianceRate * ((∫ ω in A, bracket H G t ω ∂P) - ∫ ω in A, bracket H G s ω ∂P) := by
  have := ξ.isProbability
  have hm := ξ.F.le s A ha
  have hb : MeasurableSet ((Prod.snd : ST d × Ω → Ω) ⁻¹' A) := hm.preimage measurable_snd
  have hxy t : Integrable (fun ω => X t ω * Y t ω) P :=
    (hx.memLp hw he t).integrable_mul (hy.memLp hw hf t)
  have hg t : Integrable (fun z => upTo t H z * upTo t G z) ((base d).prod P) :=
    (he.memLp_two hx.predictable t).integrable_mul (hf.memLp_two hy.predictable t)
  have u := hx.masked_increment hst ha
  have v := hy.masked_increment hst ha
  have hu := masked_energy (s := s) (t := t) hx.predictable he hm
  have hv := masked_energy (s := s) (t := t) hy.predictable hf hm
  have hU := (fieldEnergy_ne_top_iff u.predictable.measurable).mp hu
  have hV := (fieldEnergy_ne_top_iff v.predictable.measurable).mp hv
  have hc := congrArg₂ (· + ·) (u.covariance (hy.value t) hw hu (hf t))
    (v.covariance (hx.value s) hw hv (he s))
  erw [← integral_add ((u.memLp hw hu).integrable_mul (hy.memLp hw hf t))
        ((v.memLp hw hv).integrable_mul (hx.memLp hw he s)),← mul_add,
      ← integral_add (hU.integrable_mul (hf.memLp_two hy.predictable t))
        (hV.integrable_mul (he.memLp_two hx.predictable s))] at hc
  rw [← integral_sub (hxy t).integrableOn (hxy s).integrableOn,← integral_indicator hm,
      setIntegral_bracket hx.predictable hy.predictable he hf hm,
      setIntegral_bracket hx.predictable hy.predictable he hf hm,
      ← integral_sub ((hg t).indicator hb) ((hg s).indicator hb)]
  refine Eq.trans ?_ (Eq.trans hc ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    by_cases h : ω ∈ A <;> simp [h]
    ring
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ Prod.snd ⁻¹' A
  · simp only [Pi.mul_apply,indicator_of_mem h,Pi.sub_apply]
    ring
  simp only [Pi.mul_apply,indicator_of_notMem h,zero_mul,zero_add,sub_zero]

theorem IsProcess.product_martingale (hx : B.IsProcess H X) (hy : B.IsProcess G Y) (hw : ξ.White)
    (he : LocallySquareIntegrable H P) (hf : LocallySquareIntegrable G P) :
    Martingale (fun t ω => X t ω * Y t ω - B.predictableBracket H G t ω) ξ.F P := by
  have := ξ.isProbability
  have hi t : Integrable (fun ω => X t ω * Y t ω) P :=
    (hx.memLp hw he t).integrable_mul (hy.memLp hw hf t)
  have hv := bracket_integrable hx.predictable hy.predictable he hf
  have hb (t) : Integrable (B.predictableBracket H G t) P := (hv t).const_mul _
  have ha : StronglyAdapted ξ.F (fun t ω => X t ω * Y t ω - B.predictableBracket H G t ω) :=
    fun t => (((hx.adapted t).mul (hy.adapted t)).sub
      (measurable_const.mul (bracket_adapted hx.predictable hy.predictable t))).stronglyMeasurable
  refine ⟨ha, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s)
    ((hi t).sub (hb t)) (fun _ _ _ => ((hi s).sub (hb s)).integrableOn)
    ?_ (ha s).aestronglyMeasurable
  intro A hA _
  rw [integral_sub (hi s).integrableOn (hb s).integrableOn,
    integral_sub (hi t).integrableOn (hb t).integrableOn]
  unfold predictableBracket
  rw [integral_const_mul,integral_const_mul]
  have h := hx.setIntegral_product hy hw he hf hst hA
  rw [mul_sub] at h
  linarith only [h]

theorem IsProcess.square_martingale (hx : B.IsProcess H X) (hw : ξ.White)
    (he : LocallySquareIntegrable H P) :
    Martingale (fun t ω => X t ω ^ 2 - B.predictableBracket H H t ω) ξ.F P := by
  simpa only [sq] using hx.product_martingale hx hw he he

end MixedBasis
end LevyIntegration.Noise
