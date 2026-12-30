module

public import LevyIntegration.DoleansDade.Product
public import LevyIntegration.Ito.Local

@[expose] public section

/-! # The exponential Itô correction and the Doléans–Dade factor

At each jump the multiplier in the product removes exactly the nonlinear
part of the exponential increment. The additive correction below also
works for signed marks, with no exponential moment hypothesis.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

theorem exp_remainder_factor (x y : ℝ) :
    Ito.jumpRemainder exp x (y - x) = exp y * (1 - ddFactor (y - x)) := by
  rw [Ito.jumpRemainder,Real.deriv_exp,add_sub_cancel,ddFactor,neg_sub,exp_sub]
  field_simp
  ring

namespace Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

/-- Exponential change of variables. The local integral uses the uncorrected
exponential on the left. The jump sum is written with post-jump weights. -/
theorem RealPredictable.ito_exp (hR : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) :
    ∃ I, ξ.IsLocalMarkedIntegral (fun ω a => exp (leftMark d M ω a) * R ω a) I ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        HasSum (fun s : ℝ => exp (M s.toNNReal ω) *
          (1 - ddFactor (pathJump (fun r => M r ω) t s))) (exp (M t ω) - 1 - I t ω) := by
  obtain ⟨I,hi,he⟩ := hR.ito_C2 h2 hM ha hc (show ContDiff ℝ 2 exp from contDiff_exp)
  obtain ⟨_,_,hp⟩ := hR.marked_approximation h2 hM (hc.mono fun _ h => h.isRightContinuous)
  refine ⟨I,by unfold Noise.itoGradient at hi; rw [Real.deriv_exp] at hi; exact hi,?_⟩
  filter_upwards [hp,he] with ω hm h
  intro t
  have ht := h t
  rw [hm.1,exp_zero] at ht
  apply ht.congr_fun
  intro s
  by_cases hs : s ∈ Ioc 0 (t:ℝ)
  · simp only [pathJump,ite_eq_left hs,exp_remainder_factor]
  · simp [pathJump,hs,ddFactor,Ito.jumpRemainder]

end Noise
end LevyIntegration
