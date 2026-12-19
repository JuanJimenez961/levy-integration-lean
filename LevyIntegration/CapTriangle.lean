module

public import LevyIntegration.BasicTheory

@[expose] public section

/-! # Comparison of truncated sums of squares -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace LevyIntegration

theorem cap_sub_le (x y : ℝ) :
    (min 1 ‖x - y‖ₑ) ^ (2:ℝ) ≤ 2 * ((min 1 ‖x‖ₑ) ^ (2:ℝ) + (min 1 ‖y‖ₑ) ^ (2:ℝ)) := by
  have h : min 1 ‖x - y‖ₑ ≤ min 1 ‖x‖ₑ + min 1 ‖y‖ₑ := by
    rcases le_total 1 ‖x‖ₑ with hx | hx
    · rw [min_eq_left hx]
      exact (min_le_left _ _).trans le_self_add
    rcases le_total 1 ‖y‖ₑ with hy | hy
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans le_add_self
    rw [min_eq_right hx, min_eq_right hy]
    exact (min_le_right _ _).trans eNorm_sub_le
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simpa only [show (2:ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow (min 1 ‖x‖ₑ) (min 1 ‖y‖ₑ)
      (show (1:ℝ) ≤ 2 by norm_num)

private theorem cap_step (x y : ℝ) :
    min 1 (‖y‖ₑ ^ (2:ℕ)) ≤ 2 * (min 1 (‖x‖ₑ ^ (2:ℕ)) + ‖x - y‖ₑ ^ (2:ℕ)) := by
  have h := cap_sub_le x (x - y)
  simp only [sub_sub_cancel, ENNReal.rpow_two, min_pow, one_pow] at h
  exact h.trans (mul_le_mul' le_rfl (add_le_add le_rfl (min_le_right _ _)))

private theorem cap_two_steps (x a y : ℝ) :
    min 1 (‖y‖ₑ ^ (2:ℕ)) ≤ 4 * (min 1 (‖x‖ₑ ^ (2:ℕ)) + ‖a - x‖ₑ ^ (2:ℕ) +
      ‖a - y‖ₑ ^ (2:ℕ)) := by
  have h := cap_step x a
  rw [eNorm_sub_rev x a] at h
  refine (cap_step a y).trans ?_
  rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, mul_add 2 (_ + _)]
  exact mul_le_mul' le_rfl (add_le_add h (le_mul_of_one_le_left' (by norm_num)))

theorem cap_partition_le {n : ℕ} (x a y : Fin n → ℝ) :
    min 1 (∑ i, min 1 (‖y i‖ₑ ^ (2:ℕ))) ≤
      4 * (min 1 (∑ i, min 1 (‖x i‖ₑ ^ (2:ℕ))) + (∑ i, ‖a i - x i‖ₑ ^ (2:ℕ)) +
        (∑ i, ‖a i - y i‖ₑ ^ (2:ℕ))) := by
  rcases le_total 1 (∑ i, min 1 (‖x i‖ₑ ^ (2:ℕ))) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans
      ((le_self_add.trans le_self_add).trans (le_mul_of_one_le_left' (by norm_num)))
  rw [min_eq_right h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact (min_le_right _ _).trans (Finset.sum_le_sum fun i _ => cap_two_steps _ _ _)

end LevyIntegration
