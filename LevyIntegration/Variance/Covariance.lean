module

public import LevyIntegration.Variance.Exact
public import LevyIntegration.Variance.Mean
public import LevyIntegration.Variance.White
public import LevyIntegration.BasicTheory

@[expose] public section

/-!
# Covariance of integrals against centered finite-variance white noise

Factoring the second moment of the mark out of the compensated isometry
gives the real-valued white-noise isometry. Apply it to a difference of
predictable fields to obtain the covariance formula.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {I J : Ω → ℝ}

/-- Expected integrated square as a single integral on space-time and outcomes. -/
theorem fieldEnergy_prod [SFinite P] (hH : Measurable H) :
    fieldEnergy H P = ∫⁻ z, ‖H z‖ₑ ^ (2:ℝ) ∂(base d).prod P :=
  (lintegral_prod_symm' _ (hH.eNorm.pow_const (2:ℝ))).symm

theorem fieldEnergy_ne_top_iff [SFinite P] (hH : Measurable H) :
    fieldEnergy H P ≠ ∞ ↔ MemLp H 2 ((base d).prod P) := by
  rw [fieldEnergy_prod hH, ← lt_top_iff_ne_top]
  change _ ↔ eLpNorm H 2 ((base d).prod P) < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hH.aestronglyMeasurable, ENNReal.toReal_ofNat]

private theorem integral_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : X → ℝ} (hm : AEMeasurable U μ) :
    (∫ x, (U x)^2 ∂μ) = (∫⁻ x, ‖U x‖ₑ ^ (2:ℝ) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hm.pow_const (2:ℕ)).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro x
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem polarize {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U V : X → ℝ} (hu : MemLp U 2 μ) (hv : MemLp V 2 μ) :
    (∫ x, (U - V) x ^ 2 ∂μ) = (∫ x, U x ^ 2 ∂μ) + (∫ x, V x ^ 2 ∂μ)
      - 2 * (∫ x, U x * V x ∂μ) := by
  have hsum : Integrable (fun x => U x ^ 2 + V x ^ 2) μ :=
    hu.integrable_sq.add hv.integrable_sq
  have hprod : Integrable (fun x => 2 * (U x * V x)) μ := (hu.integrable_mul hv).const_mul 2
  rw [← integral_add hu.integrable_sq hv.integrable_sq, ← integral_const_mul,
    ← integral_sub hsum hprod]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply]
  ring

/-- Exact isometry of the general integral for centered finite-variance noise. -/
theorem White.energy_eq (hw : ξ.White) (hp : ξ.Predictable H)
    (hH : fieldEnergy H P ≠ ∞) (hi : ξ.IsIntegral H I) :
    (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) = ξ.variance * fieldEnergy H P :=
  (((hw.integral_iff hp hH).mp hi).energy_eq hp.jump (hw.finite_energy hp hH)).trans
    (jump_energy hp)

theorem White.memLp (hw : ξ.White) (hp : ξ.Predictable H)
    (hH : fieldEnergy H P ≠ ∞) (hi : ξ.IsIntegral H I) : MemLp I 2 P :=
  ((hw.integral_iff hp hH).mp hi).memLp_two

/-- Real-valued form of the white-noise isometry. -/
theorem White.second_moment (hw : ξ.White) (hp : ξ.Predictable H)
    (hH : fieldEnergy H P ≠ ∞) (hi : ξ.IsIntegral H I) :
    (∫ ω, I ω ^ 2 ∂P) = ξ.variance.toReal * ∫ z, H z ^ 2 ∂(base d).prod P := by
  let _ := ξ.isProbability
  rw [integral_square (hw.memLp hp hH hi).aemeasurable,
    integral_square hp.measurable.aemeasurable, hw.energy_eq hp hH hi, ENNReal.toReal_mul,
    fieldEnergy_prod hp.measurable]

/-- The two integrals are centered, so their mixed second moment is the covariance. -/
theorem White.covariance (hw : ξ.White) (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hH : fieldEnergy H P ≠ ∞) (hG : fieldEnergy G P ≠ ∞)
    (hi : ξ.IsIntegral H I) (hj : ξ.IsIntegral G J) :
    (∫ ω, I ω * J ω ∂P) = ξ.variance.toReal * ∫ z, H z * G z ∂(base d).prod P := by
  let _ := ξ.isProbability
  have hH' := (fieldEnergy_ne_top_iff hp.measurable).mp hH
  have hG' := (fieldEnergy_ne_top_iff hg.measurable).mp hG
  have hd := (fieldEnergy_ne_top_iff (hp.sub hg).measurable).mpr (hH'.sub hG')
  have h := hw.second_moment (hp.sub hg) hd (ξ.linear hp hg hi hj)
  rw [polarize (hw.memLp hp hH hi) (hw.memLp hg hG hj), polarize hH' hG',
    hw.second_moment hp hH hi, hw.second_moment hg hG hj] at h
  linarith only [h]

end LevyIntegration.Noise
