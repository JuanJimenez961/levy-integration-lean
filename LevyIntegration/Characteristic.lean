module

public import LevyIntegration.Admissible

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration

theorem abs_iff_enorm (z : ℝ) : |z| ≤ 1 ↔ ‖z‖ₑ ≤ 1 := by
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one]

/-- The correction vanishes when both truncations retain the jump or both discard it. -/
theorem drift_correction_le (h z : ℝ) :
    ‖χ (h*z) - h * χ z‖ₑ ≤ ‖h‖ₑ * (min 1 ‖h*z‖ₑ) ^ (2:ℝ) +
      (min 1 ‖z‖ₑ) ^ (2:ℝ) := by
  by_cases hz : |z| ≤ 1 <;> by_cases hx : |h*z| ≤ 1
  · simp only [χ, hx, hz, ↓reduceIte, sub_self, eNorm_zero, zero_le]
  · have hlarge := le_of_not_ge (mt (abs_iff_enorm _).mpr hx)
    rw [min_eq_left hlarge, ENNReal.one_rpow, mul_one]
    simp only [χ, ite_eq_right hx, ite_eq_left hz, zero_sub, eNorm_neg, eNorm_mul]
    exact (mul_le_of_le_one_right' ((abs_iff_enorm _).mp hz)).trans le_self_add
  · have hlarge := le_of_not_ge (mt (abs_iff_enorm _).mpr hz)
    rw [min_eq_left hlarge, ENNReal.one_rpow]
    simp only [χ, ite_eq_left hx, ite_eq_right hz, mul_zero, sub_zero]
    exact ((abs_iff_enorm _).mp hx).trans le_add_self
  · simp only [χ, hx, hz, ↓reduceIte, mul_zero, sub_self, eNorm_zero, zero_le]

namespace Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (ξ : Noise d P)

theorem scaled_two_finite (h : ℝ) : scaledMoment ξ.ν 2 h ≠ ∞ := by
  let c := 1 + ‖h‖ₑ
  have hc1 : 1 ≤ c := le_self_add
  have hct : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, eNorm_ne_top⟩
  have hct' := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 2) hct
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hct' ξ.levy) ?_
  unfold scaledMoment jumpMoment
  rw [← lintegral_const_mul' _ _ hct']
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [eNorm_mul, mul_min_of_nonneg _ _ (show 0 ≤ c from bot_le), mul_one]
  exact min_le_min hc1 (mul_le_mul' le_add_self le_rfl)

theorem characteristic_finite (h : ℝ) : ξ.characteristic h ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, ξ.scaled_two_finite h⟩


end Noise
end LevyIntegration
