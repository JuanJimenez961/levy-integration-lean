module

public import LevyIntegration.Integral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Admissibility of the difference of two integrands

For Lévy measures the drift correction is absolutely integrable at every
fixed argument. The failure of additivity of the cutoff is bounded by
the two truncated second moments. This proves closure under subtraction
before any restriction on the small and large jump exponents.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_χ : Measurable χ := by
  unfold χ
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem measurable_scaledMoment (ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    Measurable (scaledMoment ν a) := by
  have hm : Measurable fun x : ℝ × ℝ => (min 1 ‖x.1 * x.2‖ₑ) ^ a :=
    (measurable_const.min (measurable_fst.mul measurable_snd).eNorm).pow_const _
  exact hm.lintegral_prod_right'

theorem Noise.measurable_drift (ξ : Noise d P) : Measurable ξ.drift := by
  let _ := ξ.sigmaFinite
  have hm : Measurable fun x : ℝ × ℝ => χ (x.1*x.2) - x.1 * χ x.2 :=
    (measurable_χ.comp (measurable_fst.mul measurable_snd)).sub
      (measurable_fst.mul (measurable_χ.comp measurable_snd))
  exact (measurable_const.mul measurable_id).add hm.stronglyMeasurable.integral_prod_right'.measurable

theorem Noise.measurable_characteristic (ξ : Noise d P) : Measurable ξ.characteristic := by
  let _ := ξ.sigmaFinite
  exact ξ.measurable_drift.eNorm.add (measurable_scaledMoment ξ.ν 2)

theorem abs_χ_le_one (z : ℝ) : |χ z| ≤ 1 := by
  unfold χ
  split
  · assumption
  · simp

private theorem ofReal_cut_sq (z : ℝ) :
    ENNReal.ofReal ((min 1 |z|) ^ 2) = (min 1 ‖z‖ₑ) ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_min, ENNReal.ofReal_one,
    Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two]

private theorem abs_drift_correction (h z : ℝ) :
    |χ (h*z) - h * χ z| ≤ (1 + |h| ^ 2) * (min 1 |z|) ^ 2 := by
  by_cases hz : |z| ≤ 1
  · rw [show χ z = z from ite_eq_left hz, min_eq_right hz]
    by_cases hh : |h*z| ≤ 1
    · rw [show χ (h*z) = h*z from ite_eq_left hh, sub_self, abs_zero]
      positivity
    · rw [show χ (h*z) = 0 from ite_eq_right hh, zero_sub, abs_neg, add_mul,
        ← mul_pow, ← abs_mul]
      nlinarith [sq_nonneg |z|]
  · rw [show χ z = 0 from ite_eq_right hz, min_eq_left (le_of_not_ge hz), mul_zero, sub_zero]
    nlinarith [abs_χ_le_one (h*z), sq_nonneg |h|]

theorem Noise.drift_integrable (ξ : Noise d P) (h : ℝ) :
    Integrable (fun z => χ (h*z) - h * χ z) ξ.ν := by
  refine ⟨((measurable_χ.comp (measurable_const.mul measurable_id)).sub
    (measurable_const.mul measurable_χ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lt_top_iff_ne_top]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := 1 + |h| ^ 2)) ξ.levy) ?_
  unfold jumpMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs, ← ofReal_cut_sq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (abs_drift_correction h z)

/-- The cutoff is additive when both arguments have size at most 1/2.
Otherwise their truncated squared sizes sum to at least 1/4. -/
private theorem abs_cutoff_error (x y : ℝ) :
    |χ (x-y) - χ x + χ y| + (min 1 |x-y|) ^ 2 ≤
      16 * ((min 1 |x|) ^ 2 + (min 1 |y|) ^ 2) := by
  by_cases h : |x| ≤ 1/2 ∧ |y| ≤ 1/2
  · have hx : |x| ≤ 1 := by linarith [h.1]
    have hy : |y| ≤ 1 := by linarith [h.2]
    have hxy : |x-y| ≤ 1 := by linarith [h.1, h.2, abs_sub x y]
    rw [show χ (x-y) = x-y from ite_eq_left hxy, show χ x = x from ite_eq_left hx,
      show χ y = y from ite_eq_left hy, show x-y-x+y = 0 by ring, abs_zero,
      min_eq_right hx, min_eq_right hy, min_eq_right hxy]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 2,
      sq_nonneg (|x|-|y|), sq_nonneg |x|, sq_nonneg |y|]
  · have hlo : 1/4 ≤ (min 1 |x|)^2 + (min 1 |y|)^2 := by
      rw [not_and_or] at h
      rcases h with hx | hy
      · have hmx : 1/2 ≤ min 1 |x| := le_min (by norm_num) (le_of_not_ge hx)
        nlinarith [sq_nonneg (min 1 |y|)]
      · have hmy : 1/2 ≤ min 1 |y| := le_min (by norm_num) (le_of_not_ge hy)
        nlinarith [sq_nonneg (min 1 |x|)]
    have hhi : (min 1 |x-y|)^2 ≤ 1^2 :=
      pow_le_pow_left₀ (by positivity) (min_le_left _ _) _
    linarith [abs_add_le (χ (x-y) - χ x) (χ y), abs_sub (χ (x-y)) (χ x),
      abs_χ_le_one (x-y), abs_χ_le_one x, abs_χ_le_one y]

theorem cutoff_error_le (x y : ℝ) :
    ‖χ (x-y) - χ x + χ y‖ₑ + (min 1 ‖x-y‖ₑ) ^ (2 : ℝ) ≤
      16 * ((min 1 ‖x‖ₑ) ^ (2 : ℝ) + (min 1 ‖y‖ₑ) ^ (2 : ℝ)) := by
  have h := ENNReal.ofReal_le_ofReal (abs_cutoff_error x y)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_cut_sq, ofReal_cut_sq,
    ofReal_cut_sq, ← Real.eNorm_eq_ofReal_abs] at h
  norm_num at h ⊢
  exact h

theorem Noise.drift_sub (ξ : Noise d P) (h g : ℝ) :
    ξ.drift (h-g) = ξ.drift h - ξ.drift g +
      ∫ z, χ (h*z - g*z) - χ (h*z) + χ (g*z) ∂ξ.ν := by
  have he : (∫ z, χ (h*z - g*z) - χ (h*z) + χ (g*z) ∂ξ.ν) =
      (∫ z, χ ((h-g)*z) - (h-g) * χ z ∂ξ.ν) -
      (∫ z, χ (h*z) - h * χ z ∂ξ.ν) +
      (∫ z, χ (g*z) - g * χ z ∂ξ.ν) := by
    rw [← integral_sub (ξ.drift_integrable (h-g)) (ξ.drift_integrable h),
      ← integral_add ((ξ.drift_integrable (h-g)).sub' (ξ.drift_integrable h))
        (ξ.drift_integrable g)]
    apply integral_congr_ae
    filter_upwards with z
    rw [sub_mul]
    ring
  unfold Noise.drift
  rw [he]
  ring

theorem Noise.characteristic_sub_le (ξ : Noise d P) (h g : ℝ) :
    ξ.characteristic (h-g) ≤ 16 * (ξ.characteristic h + ξ.characteristic g) := by
  let D := fun z => χ (h*z - g*z) - χ (h*z) + χ (g*z)
  let M := fun (v z : ℝ) => (min 1 ‖v*z‖ₑ) ^ (2 : ℝ)
  have md : Measurable D :=
    ((measurable_χ.comp ((measurable_const.mul measurable_id).sub
      (measurable_const.mul measurable_id))).sub
      (measurable_χ.comp (measurable_const.mul measurable_id))).add
      (measurable_χ.comp (measurable_const.mul measurable_id))
  have mm (v : ℝ) : Measurable (M v) :=
    (measurable_const.min (measurable_const.mul measurable_id).eNorm).pow_const _
  have he : (∫⁻ z, ‖D z‖ₑ ∂ξ.ν) + scaledMoment ξ.ν 2 (h-g) ≤
      16 * (scaledMoment ξ.ν 2 h + scaledMoment ξ.ν 2 g) := by
    unfold scaledMoment
    rw [← lintegral_add_left md.eNorm, ← lintegral_add_left (mm h),
      ← lintegral_const_mul' _ _ (show (16 : ℝ≥0∞) ≠ ∞ by norm_num)]
    apply lintegral_mono
    intro z
    dsimp only
    rw [sub_mul]
    exact cutoff_error_le _ _
  have hd : ‖ξ.drift (h-g)‖ₑ ≤ ‖ξ.drift h‖ₑ + ‖ξ.drift g‖ₑ + ∫⁻ z, ‖D z‖ₑ ∂ξ.ν := by
    rw [ξ.drift_sub]
    exact (eNorm_add_le _ _).trans (add_le_add eNorm_sub_le
      (eNorm_integral_le_lintegral_eNorm _))
  unfold characteristic
  refine le_trans (add_le_add_left hd _) ?_
  rw [add_assoc]
  refine le_trans (add_le_add_right he _) ?_
  rw [add_add_add_comm ‖ξ.drift h‖ₑ (scaledMoment ξ.ν 2 h) ‖ξ.drift g‖ₑ,
    mul_add 16 (‖ξ.drift h‖ₑ + ‖ξ.drift g‖ₑ)]
  apply add_le_add_left
  exact le_mul_of_one_le_left bot_le (by norm_num)

/-- Subtraction preserves admissibility under the Lévy measure condition. -/
theorem Noise.admissible_sub {ξ : Noise d P} {H G : Field d Ω}
    (mH : Measurable H) (mG : Measurable G)
    (hH : ξ.admissible H) (hG : ξ.admissible G) :
    ξ.admissible (H-G) := by
  filter_upwards [hH,hG] with ω h₁ h₂
  have m₁ : Measurable fun y => ξ.characteristic (H (y,ω)) :=
    ξ.measurable_characteristic.comp (mH.comp (measurable_id.prodMk measurable_const))
  have msum : Measurable fun y => ξ.characteristic (H (y,ω)) + ξ.characteristic (G (y,ω)) :=
    m₁.add (ξ.measurable_characteristic.comp (mG.comp (measurable_id.prodMk measurable_const)))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show (16 : ℝ≥0∞) ≠ ∞ by norm_num)
    (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩)) ?_
  rw [← lintegral_add_left m₁, ← lintegral_const_mul _ msum]
  exact lintegral_mono fun _ => ξ.characteristic_sub_le _ _

end LevyIntegration
