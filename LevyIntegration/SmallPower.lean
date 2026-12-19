module

public import LevyIntegration.Integrable

@[expose] public section

/-!
# Moments of uncompensated jump sums for 0 < p ≤ 1

On each sample, every set of positive count has mass at least one. This gives
a bound for the absolute sum in terms of the sum of p-th powers. Compensation
then gives the moment estimate against the deterministic intensity.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LevyIntegration

section CountingMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} {f : X → ℝ}

/-- A function on a counting measure cannot exceed its integral on a set
of positive mass. Checking rational thresholds gives one exceptional set. -/
theorem ae_le_lintegral_of_null_of_lt_one (hμ : ∀ A : Set X, μ A < 1 → μ A = 0)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∀ᵐ x ∂μ, g x ≤ ∫⁻ y, g y ∂μ := by
  let I := ∫⁻ y, g y ∂μ
  have hcut (r : ℝ≥0∞) : ∀ᵐ x ∂μ, I < r → g x < r := by
    by_cases hr : I < r
    · have hsmall : μ {x | r ≤ g x} < 1 := by
        by_contra! hge
        exact hr.not_ge ((le_mul_of_one_le_right' hge).trans
          (mul_meas_ge_le_lintegral₀ hg.aemeasurable r))
      rw [ae_iff]
      simpa only [hr, true_implies, not_lt] using hμ _ hsmall
    · exact ae_of_all _ fun _ h => (hr h).elim
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => hcut (Real.toNNReal q))] with x hx
  by_contra! h
  obtain ⟨q, _, hq, hqx⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  exact hqx.not_ge (hx q hq).le

/-- The absolute sum is at most the p-th root of the sum of p-th powers. -/
theorem lintegral_eNorm_le_of_null_of_lt_one (hμ : ∀ A : Set X, μ A < 1 → μ A = 0)
    (hp : 0 < p) (hp1 : p ≤ 1) (hf : Measurable f) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ p⁻¹ := by
  let I := ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
  have hsub : 0 ≤ p⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr hp1)
  have hsplit (x : ℝ≥0∞) : x ^ p⁻¹ = x ^ (p⁻¹ - 1) * x := by
    simpa only [sub_add_cancel, ENNReal.rpow_one] using
      ENNReal.rpow_add_of_nonneg (x := x) _ _ hsub zero_le_one
  have hg := hf.eNorm.pow_const p
  rw [hsplit I, ← lintegral_const_mul _ hg]
  apply lintegral_mono_ae
  filter_upwards [ae_le_lintegral_of_null_of_lt_one hμ hg] with x hx
  calc
    ‖f x‖ₑ = (‖f x‖ₑ ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp.ne' _).symm
    _ = (‖f x‖ₑ ^ p) ^ (p⁻¹ - 1) * ‖f x‖ₑ ^ p := hsplit _
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hx hsub) le_rfl

/-- Finite p-sum implies absolute integrability, including when p < 1. -/
theorem integrable_of_rpow_of_null_of_lt_one (hμ : ∀ A : Set X, μ A < 1 → μ A = 0)
    (hp : 0 < p) (hp1 : p ≤ 1) (hf : Measurable f)
    (hfin : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≠ ∞) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lt_top_iff_ne_top]
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) hfin)
    (lintegral_eNorm_le_of_null_of_lt_one hμ hp hp1 hf)

/-- The constant in the p-moment estimate is one. -/
theorem eNorm_integral_rpow_le_of_null_of_lt_one (hμ : ∀ A : Set X, μ A < 1 → μ A = 0)
    (hp : 0 < p) (hp1 : p ≤ 1) (hf : Measurable f) :
    ‖∫ x, f x ∂μ‖ₑ ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have h := (eNorm_integral_le_lintegral_eNorm f).trans
    (lintegral_eNorm_le_of_null_of_lt_one hμ hp hp1 hf)
  exact (ENNReal.rpow_le_rpow h hp.le).trans_eq (ENNReal.rpow_inv_rpow hp.ne' _)

end CountingMeasure

namespace Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p : ℝ} {f : Ω → ST d × ℝ → ℝ}

/-- Compensation bounds the p-th moment of the uncompensated sum. -/
theorem poisson_moment_le (ξ : Noise d P) (hp : 0 < p) (hp1 : p ≤ 1)
    (hf : ∀ ω, Measurable (f ω))
    (hpred : ξ.MarkedPredictable (fun ω a => ‖f ω a‖ₑ ^ p)) :
    (∫⁻ ω, ‖∫ a, f ω a ∂ξ.N ω‖ₑ ^ p ∂P) ≤
      ∫⁻ ω, ∫⁻ a, ‖f ω a‖ₑ ^ p ∂ξ.intensity ∂P := by
  rw [← ξ.compensation hpred]
  apply lintegral_mono_ae
  filter_upwards [ξ.ae_null_of_lt_one] with ω hω
  exact eNorm_integral_rpow_le_of_null_of_lt_one hω hp hp1 (hf ω)

/-- Finite expected p-mass under the intensity guarantees absolute
integrability with respect to almost every sample measure. -/
theorem poisson_integrable_ae (ξ : Noise d P) (hp : 0 < p) (hp1 : p ≤ 1)
    (hf : ∀ ω, Measurable (f ω))
    (hpred : ξ.MarkedPredictable (fun ω a => ‖f ω a‖ₑ ^ p))
    (hfin : (∫⁻ ω, ∫⁻ a, ‖f ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (f ω) (ξ.N ω) := by
  rw [← ξ.compensation hpred] at hfin
  filter_upwards [ξ.ae_null_of_lt_one, ae_lt_top' hpred.aemeasurable hfin] with ω hω hi
  exact integrable_of_rpow_of_null_of_lt_one hω hp hp1 (hf ω) hi.ne

end Noise

end LevyIntegration
