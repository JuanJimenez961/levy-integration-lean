module

public import LevyIntegration.Randomization.Triplet
public import LevyIntegration.Inhomogeneous.Additivity
public import LevyIntegration.Kernel.Laws

@[expose] public section

/-! # The Lévy basis built from local triplets -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace LocalTriplet

variable {d : ℕ} (C : LocalTriplet (ST d))

abbrev noise (d : ℕ) := driver.carrier d
abbrev white (d : ℕ) := (driver.isonormal d).toGaussianWhite

def kernel : LevyKernel d (noise d).ν where
  b := C.b
  σ := C.σ
  K := uncurry C.jumps.sample
  drift_meas := C.drift_meas
  diffusion_meas := C.diffusion_meas
  mark_meas := C.jumps.sample_measurable
  levy := C.jumps.sample_levy

theorem kernel_corrected (y : ST d) (h : ℝ) : C.kernel.corrected y h = C.corrected y h :=
  (C.corrected_eq y h).symm

theorem kernel_rate (y : ST d) (h : ℝ) : C.kernel.rate y h = C.rate y h := by
  rw [LevyKernel.rate,kernel_corrected,C.rate_eq]
  rfl

theorem kernel_exponent (y : ST d) (u : ℝ) : C.kernel.exponent y u = C.exponent y u :=
  (C.exponent_eq y u).symm

def model : (noise d).KernelModel :=
  LevyKernel.model (ξ := noise d) C.kernel (white d)

theorem model_rate (y : ST d) (ω : driver.Samples d) (h : ℝ) :
    C.model.rate (y,ω) h = C.rate y h :=
  C.kernel_rate y h

variable {H : Field d (driver.Samples d)}

theorem daniell_criterion (hp : (noise d).Predictable H) :
    (∃ I, C.model.Extension H I) ↔
      ∀ᵐ ω ∂driver.probabilityMeasure d, (∫⁻ y, C.rate y (H (y,ω)) ∂base d) ≠ ∞ := by
  rw [C.model.full_daniell_criterion hp]
  simp only [KernelModel.Admissible,KernelModel.mass,model_rate]

theorem process_criterion (hp : (noise d).Predictable H) :
    (∃ X, C.model.IsProcess H X ∧ Adapted (noise d).F X ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime (noise d).F τ → C.model.IsProcess (stopAt τ H) (stoppedProcess X τ)) ↔
    ∀ t, ∀ᵐ ω ∂driver.probabilityMeasure d,
      (∫⁻ y, C.rate y (upTo t H (y,ω)) ∂base d) ≠ ∞ := by
  rw [C.model.full_process_criterion hp]
  simp only [KernelModel.LocallyAdmissible,KernelModel.Admissible,KernelModel.mass,model_rate]

theorem integrated_charFun {f : ST d → ℝ} {I : driver.Samples d → ℝ}
    (hi : C.model.IsIntegral (deterministic f) I) (hf : Measurable f) (u : ℝ) :
    charFun ((driver.probabilityMeasure d).map I) u =
      Complex.exp (∫ y, C.exponent y (u*f y) ∂base d) := by
  rw [LevyKernel.integrated_charFun (L := C.kernel) (W := white d) hi hf]
  exact congrArg Complex.exp (integral_congr_ae (ae_of_all _ fun y => C.kernel_exponent y _))

end LocalTriplet
end LevyIntegration
