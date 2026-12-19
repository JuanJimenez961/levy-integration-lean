module

public import LevyIntegration.BasicTheory

@[expose] public section

/-!
# A finite random sign estimate

Averaging over sign changes detects the sum of the squared increments.
Pairing opposite signs gives the second and fourth moments. A quartic
minorant then yields the bound for the truncated absolute value.
-/

open scoped ENNReal
open Finset
noncomputable section
namespace LevyIntegration

variable {ι : Type} [Fintype ι]

private def signSum (x : ι → ℝ) (A : Finset ι) (s : ι → Bool) : ℝ :=
  ∑ i ∈ A, if s i then x i else -x i

private theorem pair_signs [DecidableEq ι] (x : ι → ℝ) {A : Finset ι} {i : ι}
    (hi : i ∉ A) (f : ℝ → ℝ) :
    2 * ∑ s, f (signSum x (insert i A) s) =
      ∑ s, (f (signSum x A s + x i) + f (signSum x A s - x i)) := by
  let flip : (ι → Bool) → ι → Bool := fun s => Function.update s i (!s i)
  have inv : Function.Involutive flip := by
    intro s
    simp [flip]
  let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, inv, inv⟩
  have he : ∀ s, signSum x A (e s) = signSum x A s := by
    intro s
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by rintro rfl; exact hi hj
    rw [show e s j = s j from Function.update_of_ne hji _ _]
  rw [two_mul]
  conv_lhs => lhs; rw [← e.sum_comp (fun s => f (signSum x (insert i A) s))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hins (t : ι → Bool) : signSum x (insert i A) t =
      (if t i then x i else -x i) + signSum x A t := sum_insert hi
  rw [hins, hins, he]
  have he' : e s i = !s i := Function.update_self _ _ _
  cases hs : s i <;> simp [he', hs, sub_eq_add_neg, add_comm]

variable [DecidableEq ι]

private theorem sign_moments (x : ι → ℝ) (A : Finset ι) :
    (∑ s, signSum x A s ^ 2) = (Fintype.card (ι → Bool) : ℝ) * (∑ i ∈ A, x i ^ 2) ∧
    (∑ s, signSum x A s ^ 4) ≤ 3 * Fintype.card (ι → Bool) * (∑ i ∈ A, x i ^ 2)^2 := by
  induction A using Finset.induction_on with
  | empty => simp [signSum]
  | @insert i A hi ih =>
    constructor
    · have h := pair_signs x hi (fun t => t ^ 2)
      simp only [show ∀ y : ℝ, (y + x i)^2 + (y - x i)^2 = 2 * y^2 + 2 * x i^2 by
        intro y; ring, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ih.1] at h
      rw [sum_insert hi]
      linarith only [h]
    · have h := pair_signs x hi (fun t => t ^ 4)
      simp only [show ∀ y : ℝ, (y + x i)^4 + (y - x i)^4 =
          2 * y^4 + (12 * x i^2) * y^2 + 2 * x i^4 by intro y; ring,
        sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ih.1] at h
      rw [sum_insert hi]
      have hx : 0 ≤ (Fintype.card (ι → Bool) : ℝ) * x i^4 := by positivity
      linarith only [h, ih.2, hx]

private theorem quartic_minorant {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    min 1 v * (6 * v * y^2 - y^4) ≤ 9 * v^2 * min 1 |y| := by
  have hm : 0 ≤ min 1 v := le_min zero_le_one hv
  rcases le_total |y| 1 with hy | hy
  · rw [min_eq_right hy]
    have hs : y^2 ≤ |y| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    calc
      _ ≤ min 1 v * (6 * v * y^2) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hm
      _ ≤ v * (6 * v * |y|) := mul_le_mul (min_le_right _ _)
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) hv
      _ ≤ _ := by nlinarith [show 0 ≤ v^2 * |y| by positivity]
  · rw [min_eq_left hy]
    calc
      _ ≤ min 1 v * (9 * v^2) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (y^2 - 3 * v)]) hm
      _ ≤ 1 * (9 * v^2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := mul_comm _ _

private theorem real_sign_bound (x : ι → ℝ) :
    min 1 (∑ i, x i ^ 2) * (Fintype.card (ι → Bool) : ℝ) ≤
      100 * (∑ s, min 1 |signSum x univ s|) := by
  let v := ∑ i, x i ^ 2
  let n : ℝ := Fintype.card (ι → Bool)
  let y := signSum x univ
  let m := ∑ s, min 1 |y s|
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ m := sum_nonneg fun _ _ => le_min zero_le_one (abs_nonneg _)
  change min 1 v * n ≤ 100 * m
  rcases hv.eq_or_lt with h | h
  · rw [← h, min_eq_right zero_le_one, zero_mul]
    positivity
  have h₂ : (∑ s, y s ^ 2) = n * v := (sign_moments x univ).1
  have h₄ : (∑ s, y s ^ 4) ≤ 3 * n * v ^ 2 := (sign_moments x univ).2
  have hk := sum_le_sum (s := univ) (fun s _ => quartic_minorant hv (y s))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, h₂, ← mul_sum] at hk
  have hl := mul_le_mul_of_nonneg_left h₄ (le_min zero_le_one hv)
  change _ ≤ 9 * v^2 * m at hk
  apply le_of_mul_le_mul_left _ (show 0 < 3 * v^2 by positivity)
  linarith only [hl, hk, show 0 ≤ v^2 * m by positivity]

/-- The capped sum of squares is bounded by a constant times the mean
capped absolute value of the signed sums. The signs range over the full
finite cube, so the inequality needs no auxiliary probability space. -/
theorem random_sign_bound (x : ι → ℝ) :
    min 1 (∑ i, min 1 (‖x i‖ₑ ^ (2:ℕ))) ≤
      100 * (∑ s : ι → Bool, min 1 ‖∑ i, (if s i then x i else -x i)‖ₑ) /
        (Fintype.card (ι → Bool) : ℝ≥0∞) := by
  have hn : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
  have h := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hn).mpr (real_sign_bound x))
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 100),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_min zero_le_one (abs_nonneg _))] at h
  have hn' : ENNReal.ofReal (100:ℝ) = 100 := by norm_num
  simp only [hn', ENNReal.ofReal_min, ENNReal.ofReal_one, ← Real.eNorm_eq_ofReal_abs,
    signSum] at h
  refine le_trans (min_le_min le_rfl (sum_le_sum fun i _ => ?_)) h
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact min_le_right _ _

end LevyIntegration
