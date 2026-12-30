module

public import LevyIntegration.DoleansDade.Product
public import LevyIntegration.Ito.JumpRemainder
import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section

/-! # The Doléans–Dade product for signed jumps

No sign restriction is needed for absolute convergence. A jump of
size -1 kills the product. This result is pathwise and independent of
the continuous part of a possible driver.
-/

open Real Set Filter MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace LevyIntegration

private theorem ddFactor_local {x : ℝ} (hx : x ^ 2 ≤ 1) :
    ‖ddFactor x - 1‖ ≤ (exp 1 * exp 1) * x ^ 2 := by
  have h : x ∈ Icc (-1:ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv (deriv exp) z‖ ≤ exp 1 := by
    intro z hz
    simp only [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hz.2
  have hr := Ito.remainder_bound (f := exp) contDiff_exp (exp_pos 1).le hb
    (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by simp) h
  simp only [Ito.jumpRemainder, sub_zero, zero_add, exp_zero, Real.deriv_exp, one_mul] at hr
  have he : ddFactor x - 1 = -(exp (-x) * (exp x - 1 - x)) := by
    unfold ddFactor
    have he' : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination he'
  rw [he, norm_neg, norm_mul, mul_assoc (exp 1)]
  have hx' : ‖exp (-x)‖ ≤ exp 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by linarith [h.1])
  exact mul_le_mul hx' hr (norm_nonneg _) (exp_pos _).le

/-- Absolute convergence and the exact zero criterion, including signed
jumps of size less than or equal to -1. -/
theorem ddFactor_signed {ι : Type*} {u : ι → ℝ} (hs : Summable fun i => u i ^ 2) :
    Summable (fun i => ‖ddFactor (u i) - 1‖) ∧ Multipliable (fun i => ddFactor (u i)) ∧
      ((∏' i, ddFactor (u i)) = 0 ↔ ∃ i, u i = -1) := by
  let g := fun i => ddFactor (u i) - 1
  have hg : Summable g := by
    apply (hs.mul_left (exp 1 * exp 1)).of_norm_bounded_eventually
    filter_upwards [hs.tendsto_cofinite_zero.eventually_le_const zero_lt_one]
      with i hi using ddFactor_local hi
  have he : (fun i => ddFactor (u i)) = fun i => 1 + g i := by
    funext i
    simp [g]
  refine ⟨hg.norm, he.symm ▸ Real.multipliable_one_add_of_summable hg, ?_⟩
  constructor
  · contrapose!
    intro h
    rw [he]
    apply tprod_one_add_ne_zero_of_summable _ hg.norm
    intro i
    rw [← congrFun he i, ddFactor]
    exact mul_ne_zero (fun heq => h i (by linarith)) (exp_ne_zero _)
  · rintro ⟨i,hi⟩
    exact tprod_of_exists_eq_zero ⟨i, by simp [ddFactor,hi]⟩

/-- Pure-jump product expression with initial value one. -/
def ddPath (X : ℝ≥0 → ℝ) (t : ℝ≥0) :=
  exp (X t - X 0) * ∏' s, ddFactor (pathJump X t s)

theorem ddPath_eq_zero_iff {X : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hs : Summable fun s => pathJump X t s ^ 2) :
    ddPath X t = 0 ↔ ∃ s, pathJump X t s = -1 := by
  rw [ddPath, mul_eq_zero, or_iff_right (exp_ne_zero _)]
  exact (ddFactor_signed hs).2.2

/-- The pathwise product for a compensated, possibly signed, marked driver. -/
theorem Noise.RealPredictable.exists_signed_product {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P} {R : MarkField d Ω}
    (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) ∧
      Martingale M ξ.F P ∧ ∀ᵐ ω ∂P,
        let X := fun t => M t ω
        IsCadlag X ∧ ∀ t : ℝ≥0,
          Summable (fun s => ‖ddFactor (pathJump X t s) - 1‖) ∧
          Multipliable (fun s => ddFactor (pathJump X t s)) ∧
          (ddPath X t = 0 ↔ ∃ s, pathJump X t s = -1) := by
  obtain ⟨M,hM,hm,hp⟩ := hR.exists_ito_jumps hf
  refine ⟨M,hM,hm,?_⟩
  filter_upwards [hp] with ω hω
  refine ⟨hω.1,fun t => ?_⟩
  have hs := (hω.2 t).1.summable
  exact ⟨(ddFactor_signed hs).1,(ddFactor_signed hs).2.1,ddPath_eq_zero_iff hs⟩

end LevyIntegration
