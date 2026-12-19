module

public import LevyIntegration.RealMark

@[expose] public section

/-!
# Finite variance white noise

The noise data already contain the Lévy measure and drift. Under the truncation
χ(z) = z 1_{|z| ≤ 1}, centering requires subtracting the first moment of the large
jumps. No absolute first moment at the origin is needed.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}

/-- The second moment of the marks, or variance per unit volume when centered. -/
def variance (ξ : Noise d P) : ℝ≥0∞ :=
  ∫⁻ z, ‖z‖ₑ ^ (2 : ℝ) ∂ξ.ν

/-- Centered finite-variance white noise as a specialization of the given basis. -/
structure White (ξ : Noise d P) : Prop where
  finite : ξ.variance ≠ ∞
  centered : ξ.b = -(∫ z in {z : ℝ | 1 < |z|}, z ∂ξ.ν)

/-- Expected space-time squared norm of a field on positive times. -/
def fieldEnergy (H : Field d Ω) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ y, ‖H (y,ω)‖ₑ ^ (2 : ℝ) ∂base d ∂P

theorem mark_energy (ξ : Noise d P) (h : ℝ) :
    (∫⁻ z, ‖h * z‖ₑ ^ (2 : ℝ) ∂ξ.ν) = ξ.variance * ‖h‖ₑ ^ (2 : ℝ) := by
  simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top), mul_comm]
  rfl

/-- Integration in the mark variable factors out the variance. -/
theorem jump_energy_path (hH : ξ.Predictable H) (ω : Ω) :
    (∫⁻ a, ‖jump H ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity) =
      ξ.variance * ∫⁻ y, ‖H (y,ω)‖ₑ ^ (2 : ℝ) ∂base d := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (fun y => H (y, ω)) := hH.measurable.comp measurable_prodMk_right
  rw [intensity, lintegral_prod _ (((hH.jump.path ω).eNorm.pow_const (2:ℝ)).aemeasurable),
    ← lintegral_const_mul _ (hm.eNorm.pow_const (2 : ℝ))]
  exact lintegral_congr fun y => ξ.mark_energy (H (y, ω))

/-- The expected squared norm of the marked lift of a predictable field. -/
theorem jump_energy (hH : ξ.Predictable H) :
    (∫⁻ ω, ∫⁻ a, ‖jump H ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) =
      ξ.variance * fieldEnergy H P := by
  have hm : Measurable (fun p : Ω × ST d => H (p.2, p.1)) := hH.measurable.comp measurable_swap
  rw [fieldEnergy, ← lintegral_const_mul _ (hm.eNorm.pow_const (2 : ℝ)).lintegral_prod_right']
  exact lintegral_congr (jump_energy_path hH)

theorem White.finite_energy (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) :
    (∫⁻ ω, ∫⁻ a, ‖jump H ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  rw [jump_energy hH]
  exact ENNReal.mul_ne_top hw.finite hE

end LevyIntegration.Noise
