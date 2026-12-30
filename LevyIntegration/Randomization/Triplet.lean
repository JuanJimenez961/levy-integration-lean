module

public import LevyIntegration.Randomization.Realization
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import LevyIntegration.Inhomogeneous.Exponent

@[expose] public section

/-! # Local characteristics specified directly by a kernel of Lévy measures -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

/-- A measurable family of real triplets. The coefficient σ is a signed
square root of the continuous variance. The drift uses the truncation χ. -/
structure LocalTriplet (α : Type*) [MeasurableSpace α] where
  b : α → ℝ
  σ : α → ℝ
  jumps : JumpKernel α
  drift_meas : Measurable b
  diffusion_meas : Measurable σ

namespace LocalTriplet

variable (C : LocalTriplet α)

def corrected (x : α) (h : ℝ) :=
  C.b x * h + ∫ z, χ (h*z) - h * χ z ∂C.jumps.measure x

def rate (x : α) (h : ℝ) :=
  ‖C.corrected x h‖ₑ + (∫⁻ z, cutSquare (h*z) ∂C.jumps.measure x) + markSquare (C.σ x * h)

def exponent (x : α) (u : ℝ) : ℂ :=
  ↑(C.b x * u) * Complex.I + (∫ z, jumpTerm u z ∂C.jumps.measure x) +
    (-(↑((u * C.σ x)^2) : ℂ) / 2)

theorem corrected_eq (x : α) (h : ℝ) :
    C.corrected x h = C.b x * h +
      ∫ z, χ (h * C.jumps.sample x z) - h * χ (C.jumps.sample x z) ∂reference := by
  rw [corrected,C.jumps.sample_integral x (f := fun z => χ (h*z) - h * χ z)
    ((measurable_χ.comp (measurable_const.mul measurable_id)).sub
      (measurable_const.mul measurable_χ)) (by simp [χ])]

theorem rate_eq (x : α) (h : ℝ) :
    C.rate x h = ‖C.corrected x h‖ₑ +
      (∫⁻ z, cutSquare (h * C.jumps.sample x z) ∂reference) + markSquare (C.σ x * h) := by
  rw [rate,C.jumps.sample_lintegral x (f := fun z => cutSquare (h*z))
    (cutSquare_meas.comp (measurable_const.mul measurable_id)) (by simp)]

theorem exponent_eq (x : α) (u : ℝ) :
    C.exponent x u = ↑(C.b x * u) * Complex.I +
      (∫ z, jumpTerm u (C.jumps.sample x z) ∂reference) + (-(↑((u * C.σ x)^2) : ℂ) / 2) := by
  rw [exponent,C.jumps.sample_integral x (measurable_jumpTerm u) (jumpTerm_zero u)]

@[simp] theorem rate_zero (x : α) : C.rate x 0 = 0 := by simp [rate,corrected,χ]

theorem rate_one (x : α) :
    C.rate x 1 = ‖C.b x‖ₑ + (∫⁻ z, cutSquare z ∂C.jumps.measure x) + markSquare (C.σ x) := by
  simp [rate,corrected]

@[simp] theorem exponent_zero (x : α) : C.exponent x 0 = 0 := by
  simp [exponent,jumpTerm,phase]

theorem rate_finite (x : α) (h : ℝ) : C.rate x h ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,
    KernelModel.scaled_mark_finite (f := id) (C.jumps.levy x) h⟩,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top⟩

private abbrev lifted : Kernel (α × ℝ) ℝ := C.jumps.measure.comap (Prod.fst : α × ℝ → α) measurable_fst

theorem corrected_measurable : Measurable (uncurry C.corrected) := by
  have hi : Measurable (fun p : (α × ℝ) × ℝ =>
      χ (p.1.2 * p.2) - p.1.2 * χ p.2) :=
    (measurable_χ.comp (measurable_fst.snd.mul measurable_snd)).sub
      (measurable_fst.snd.mul (measurable_χ.comp measurable_snd))
  exact ((C.drift_meas.comp measurable_fst).mul measurable_snd).add
    (hi.stronglyMeasurable.integral_kernel_prod_right' (κ := C.lifted)).measurable

theorem rate_measurable : Measurable (uncurry C.rate) := by
  have hi : Measurable (fun p : (α × ℝ) × ℝ => cutSquare (p.1.2 * p.2)) :=
    cutSquare_meas.comp (measurable_fst.snd.mul measurable_snd)
  exact (C.corrected_measurable.eNorm.add
    (hi.lintegral_kernel_prod_right' (κ := C.lifted))).add
    (markSquare_meas.comp ((C.diffusion_meas.comp measurable_fst).mul measurable_snd))

theorem exponent_measurable : Measurable (uncurry C.exponent) := by
  have hi : Measurable (fun p : (α × ℝ) × ℝ => jumpTerm p.1.2 p.2) := by
    unfold jumpTerm phase
    have hχ := measurable_χ
    fun_prop
  have hc := Complex.continuous_ofReal.measurable
  exact (((hc.comp ((C.drift_meas.comp measurable_fst).mul measurable_snd)).mul_const _).add
    (hi.stronglyMeasurable.integral_kernel_prod_right' (κ := C.lifted)).measurable).add
    ((hc.comp ((measurable_snd.mul (C.diffusion_meas.comp measurable_fst)).pow_const
      (2:ℕ))).neg.div_const _)

end LocalTriplet
end LevyIntegration
