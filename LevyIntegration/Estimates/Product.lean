module

public import LevyIntegration.Estimates.Marked
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-! # Strong orthogonality of Gaussian and jump martingales -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

namespace GaussianWhite

/-- A square-integrable martingale with compensated Poisson values
is strongly orthogonal to the Gaussian process. The mark field representing
each value is allowed to vary with the horizon. -/
theorem IsProcess.orthogonal_martingale (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P)
    (hm : Martingale Y ξ.F P)
    (hy : ∀ t, ∃ R, ξ.RealPredictable R ∧
      (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ ∧ ξ.CompensatedL2 R (Y t)) :
    Martingale (fun t ω => X t ω * Y t ω) ξ.F P := by
  have := ξ.isProbability
  choose F hp hf hi using hy
  have hX (t) := (hx.integral he t).memLp
  have hY (t) := (hi t).memLp_two
  have hu t : Integrable (fun ω => X t ω * Y t ω) P := (hX t).integrable_mul (hY t)
  have ha : StronglyAdapted ξ.F (fun t ω => X t ω * Y t ω) :=
    fun t => ((hx.adapted t).mul (hm.stronglyAdapted t).measurable).stronglyMeasurable
  refine ⟨ha,fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s)
    (hu t) (fun _ _ _ => (hu s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  have h := (hx.masked_increment he hst hA).orthogonal (hi t) (hp t) (hf t)
  have hst' : Integrable (fun ω => X s ω * Y t ω) P := (hX s).integrable_mul (hY t)
  have h' : (∫ ω in A, X t ω * Y t ω ∂P) = ∫ ω in A, X s ω * Y t ω ∂P := by
    apply sub_eq_zero.mp
    rw [← integral_sub (hu t).integrableOn hst'.integrableOn,← integral_indicator (ξ.F.le s A hA)]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with ω
    by_cases hω : ω ∈ A <;> simp [hω,sub_mul]
  rw [h']
  have hq : Integrable (X s * Y t) P := hst'
  erw [← setIntegral_condExp (ξ.F.le s) hq hA]
  apply setIntegral_congr_ae (ξ.F.le s A hA)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left
    (hx.adapted s).stronglyMeasurable hq (hm.integrable t),hm.condExp_ae_eq hst] with ω hu hv
  simp [hu,hv]

theorem IsProcess.orthogonal_marked (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P)
    (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hy : ∀ t, ξ.CompensatedL2 (markUpTo t R) (Y t)) (ha : Adapted ξ.F Y) :
    Martingale (fun t ω => X t ω * Y t ω) ξ.F P :=
  hx.orthogonal_martingale he (hp.marked_martingale hf hy ha)
    fun t => ⟨_,hp.markUpTo t,markUpTo_second t hf,hy t⟩

theorem IsProcess.orthogonal_white (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P)
    (hw : ξ.White) (hq : ξ.Predictable G) (hf : LocallySquareIntegrable G P)
    (hy : ξ.IsIntegralProcess G Y) : Martingale (fun t ω => X t ω * Y t ω) ξ.F P :=
  hx.orthogonal_martingale he (hw.martingale hq hf hy)
    fun t => ⟨_,(hq.upTo t).jump,hw.finite_energy (hq.upTo t) (hf t),
      (hw.integral_iff (hq.upTo t) (hf t)).mp (hy t)⟩

end GaussianWhite
end LevyIntegration.Noise
