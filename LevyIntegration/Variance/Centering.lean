module

public import LevyIntegration.Variance.Energy
public import LevyIntegration.LocalMoment

@[expose] public section

/-!
# The centering correction

The drift of a transformed jump h z cancels precisely the uncompensated
term above one. All integrations below use the difference x − χ(x) as
one function. Its two summands need not be separately integrable.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}

/-- A large transformed jump is absolutely integrable, even with infinitely
many small jumps in the original basis. -/
theorem White.tail_integrable (hw : ξ.White) (h : ℝ) :
    Integrable (fun z => h*z - χ (h*z)) ξ.ν := by
  have hm : Measurable (fun z : ℝ => h*z) := measurable_const.mul measurable_id
  have hf : (∫⁻ z, ‖h*z‖ₑ ^ (2 : ℝ) ∂ξ.ν) ≠ ∞ := by
    rw [ξ.mark_energy]
    exact ENNReal.mul_ne_top hw.finite (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
  simpa only [adjust, show (1:ℝ) ≤ 2 by norm_num, ↓reduceIte] using
    (tendsto_adjust (by norm_num : (0:ℝ) < 2) hm hm hf (by simp)).1

/-- The drift b implements compensation of the large original marks. -/
theorem White.drift_base (hw : ξ.White) :
    ξ.b = -(∫ z, z - χ z ∂ξ.ν) := by
  have hs : MeasurableSet {z : ℝ | 1 < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hw.centered, ← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : |z| ≤ 1
  · simp [indicator,χ,hz,not_lt.mpr hz]
  · simp [indicator,χ,hz,lt_of_not_ge hz]

/-- The drift of the transformed integral under the standard truncation. -/
theorem White.drift_eq (hw : ξ.White) (h : ℝ) :
    ξ.drift h = -(∫ z, h*z - χ (h*z) ∂ξ.ν) := by
  have hi : Integrable (fun z => z - χ z) ξ.ν := by
    simpa only [one_mul] using hw.tail_integrable 1
  have he : (∫ z, χ (h*z) - h*χ z ∂ξ.ν) =
      h * (∫ z, z - χ z ∂ξ.ν) - ∫ z, h*z - χ (h*z) ∂ξ.ν := by
    rw [← integral_const_mul, ← integral_sub (hi.const_mul h) (hw.tail_integrable h)]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [drift, hw.drift_base, he]
  ring

theorem White.characteristic_le (hw : ξ.White) (h : ℝ) :
    ξ.characteristic h ≤ 2 * ∫⁻ z, ‖h*z‖ₑ ^ (2 : ℝ) ∂ξ.ν := by
  rw [characteristic, hw.drift_eq, eNorm_neg, two_mul]
  refine add_le_add ((eNorm_integral_le_lintegral_eNorm _).trans ?_) ?_
  · apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : |h*z| ≤ 1
    · rw [show χ (h*z) = h*z from ite_eq_left hz, sub_self, eNorm_zero]
      exact bot_le
    · have he : 1 ≤ ‖h*z‖ₑ := le_of_not_ge (mt (abs_iff_enorm _).mpr hz)
      rw [show χ (h*z) = 0 from ite_eq_right hz, sub_zero, ENNReal.rpow_two, pow_two]
      exact le_mul_of_one_le_right bot_le he
  · exact lintegral_mono fun _ => ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num)

/-- Pathwise square integrability already suffices for the general integral.
There is no expectation in this assumption. -/
theorem White.admissible_of_path (hw : ξ.White) (hH : ξ.Predictable H)
    (hf : ∀ᵐ ω ∂P, (∫⁻ a, ‖jump H ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity) ≠ ∞) :
    ξ.admissible H := by
  let _ := ξ.sigmaFinite
  filter_upwards [hf] with ω hω
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show (2:ℝ≥0∞) ≠ ∞ by norm_num) hω) ?_
  rw [intensity, lintegral_prod _ (((hH.jump.path ω).eNorm.pow_const (2:ℝ)).aemeasurable),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun y => hw.characteristic_le (H (y,ω))

theorem White.admissible (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) : ξ.admissible H :=
  hw.admissible_of_path hH (hH.jump.finite_path (hw.finite_energy hH hE))

/-- Full compensation removes the extra drift from localization. -/
theorem White.localDrift_zero (hw : ξ.White) (H : Field d Ω) (ω : Ω) :
    ξ.localDrift 2 H (jump H) ω = 0 := by
  simp only [localDrift, correction, show (1:ℝ) ≤ 2 by norm_num, ↓reduceIte,
    jump, hw.drift_eq, neg_add_cancel, integral_zero]

end LevyIntegration.Noise
