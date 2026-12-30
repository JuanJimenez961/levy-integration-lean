module

public import LevyIntegration.Inhomogeneous.Data

@[expose] public section

/-! # The σ-finite control measure of an inhomogeneous kernel -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ξ.ν}

variable {D : Set (ST d)}

@[simp] theorem rate_zero (L : LevyKernel d ν) (y : ST d) : L.rate y 0 = 0 := by
  simp [rate,corrected,χ]

theorem rate_one (L : LevyKernel d ν) (y : ST d) :
    L.rate y 1 = ‖L.b y‖ₑ + (∫⁻ z, cutSquare (L.K (y,z)) ∂ν) + markSquare (L.σ y) := by
  simp [rate,corrected]

theorem rate_meas (L : LevyKernel d ν) [SigmaFinite ν] (hf : Measurable f) :
    Measurable (fun y => L.rate y (f y)) := by
  exact ((L.corrected_meas hf).eNorm.add (cutSquare_meas.comp (L.transformed_meas hf)).lintegral_prod_right').add
    (markSquare_meas.comp (L.diffusion_meas.mul hf))

theorem rate_finite (L : LevyKernel d ν) (y : ST d) (h : ℝ) : L.rate y h ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,
    KernelModel.scaled_mark_finite (f := fun z => L.K (y,z)) (L.levy y) h⟩,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top⟩

def control (L : LevyKernel d ν) : Measure (ST d) :=
  (base d).withDensity (fun y => L.rate y 1)

instance (L : LevyKernel d ν) : SigmaFinite L.control :=
  SigmaFinite.withDensity_of_ne_top' (fun y => L.rate_finite y 1)

theorem control_apply (L : LevyKernel d ν) (hD : MeasurableSet D) :
    L.control D = ∫⁻ y, L.rate y (D.indicator 1 y) ∂base d := by
  rw [control,withDensity_apply _ hD,← lintegral_indicator hD]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ D <;> simp [h]

/-- A window need not have finite Lebesgue volume. -/
abbrev Window (L : LevyKernel d ν) := {D : Set (ST d) // MeasurableSet D ∧ L.control D ≠ ∞}

theorem window_iff (L : LevyKernel d ξ.ν) (W : ξ.GaussianWhite) (hD : MeasurableSet D) :
    (∃ I, (L.model W).Extension (deterministic (D.indicator 1)) I) ↔ L.control D ≠ ∞ := by
  rw [L.integrable_iff W (measurable_one.indicator hD),L.control_apply hD]
  rfl

end LevyKernel
end LevyIntegration
