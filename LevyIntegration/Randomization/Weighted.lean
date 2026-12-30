module

public import LevyIntegration.Randomization.Scaling
public import LevyIntegration.Randomization.Triplet

@[expose] public section

/-! # Predictable weights and the change of truncation -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace LocalTriplet

variable (C : LocalTriplet α)

/-- At (x,h) the jump kernel is the image under z ↦ h*z, restricted
to nonzero jumps. The drift includes the change of truncation. -/
def weighted : LocalTriplet (α × ℝ) where
  b := uncurry C.corrected
  σ q := C.σ q.1 * q.2
  jumps := C.jumps.scaled
  drift_meas := C.corrected_measurable
  diffusion_meas := (C.diffusion_meas.comp measurable_fst).mul measurable_snd

theorem weighted_corrected (x : α) (h a : ℝ) :
    C.weighted.corrected (x,h) a = C.corrected x (a*h) := by
  change C.corrected x h * a + (∫ z, χ (a*z) - a * χ z ∂C.jumps.scaled.measure (x,h)) = _
  rw [C.jumps.scaled_integral x h (f := fun z => χ (a*z) - a*χ z)
    ((measurable_χ.comp (measurable_const.mul measurable_id)).sub
      (measurable_const.mul measurable_χ)) (by simp [χ])]
  have he := KernelModel.correction_chain measurable_id (C.jumps.levy x) a h
  simp only [id_eq] at he
  rw [he,corrected,corrected]
  ring

theorem weighted_rate (x : α) (h a : ℝ) :
    C.weighted.rate (x,h) a = C.rate x (a*h) := by
  rw [rate,weighted_corrected,rate]
  change _ + (∫⁻ z, cutSquare (a*z) ∂C.jumps.scaled.measure (x,h)) +
    markSquare (C.σ x * h * a) = _
  rw [C.jumps.scaled_lintegral x h (f := fun z => cutSquare (a*z))
    (cutSquare_meas.comp (measurable_const.mul measurable_id)) (by simp)]
  simp only [mul_assoc,mul_comm h a]

theorem weighted_exponent (x : α) (h u : ℝ) :
    C.weighted.exponent (x,h) u = C.exponent x (u*h) := by
  change ↑(C.corrected x h * u) * Complex.I +
    (∫ z, jumpTerm u z ∂C.jumps.scaled.measure (x,h)) +
    (-(↑((u * (C.σ x*h))^2) : ℂ) / 2) = _
  rw [C.jumps.scaled_integral x h (measurable_jumpTerm u) (jumpTerm_zero u)]
  have he := LevyKernel.jumpTerm_scale measurable_id (C.jumps.levy x) h u
  simp only [id_eq] at he
  rw [exponent,corrected,he]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

end LocalTriplet
end LevyIntegration
