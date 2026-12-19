module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace LevyIntegration

/-- The truncated absolute moment of order a at radius r. The range includes infinity. -/
noncomputable def jumpMoment (ν : Measure ℝ) (a : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, (min r ‖z‖ₑ) ^ a ∂ν

/-- Φ_a(h) for positive a. -/
noncomputable def scaledMoment (ν : Measure ℝ) (a h : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, (min 1 ‖h * z‖ₑ) ^ a ∂ν

/-- The scaling identity used at large values of the integrand. -/
theorem scaledMoment_eq (ν : Measure ℝ) {a h : ℝ} (ha : 0 ≤ a) (hh : h ≠ 0) :
    scaledMoment ν a h = ‖h‖ₑ ^ a * jumpMoment ν a ‖h‖ₑ⁻¹ := by
  unfold scaledMoment jumpMoment
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha eNorm_ne_top)]
  apply lintegral_congr
  intro z
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ha, mul_min_of_nonneg _ _ (show 0 ≤ ‖h‖ₑ from bot_le),
    ENNReal.mul_inv_cancel (eNorm_ne_zero.mpr hh) eNorm_ne_top, eNorm_mul]

end LevyIntegration
