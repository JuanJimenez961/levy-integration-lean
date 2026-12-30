module

public import LevyIntegration.Kernel.Extension
public import LevyIntegration.Marked.Law

@[expose] public section

/-! # Deterministic space–time Lévy kernels -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

/-- Characteristics relative to Lebesgue control and a fixed measure on
real marks. At a point y the Lévy measure is the image under K(y,·),
with the atom at zero removed. The diffusion coefficient may have either sign. -/
structure LevyKernel (d : ℕ) (ν : Measure ℝ) where
  b : ST d → ℝ
  σ : ST d → ℝ
  K : Mark d → ℝ
  drift_meas : Measurable b
  diffusion_meas : Measurable σ
  mark_meas : Measurable K
  levy : ∀ y, (∫⁻ z, cutSquare (K (y,z)) ∂ν) ≠ ∞

namespace LevyKernel

def model (L : LevyKernel d ξ.ν) (W : ξ.GaussianWhite) : ξ.KernelModel where
  W := W
  b := deterministic L.b
  σ := deterministic L.σ
  K := fun _ => L.K
  drift_pred := ξ.deterministic_predictable L.drift_meas
  diffusion_pred := ξ.deterministic_predictable L.diffusion_meas
  mark_pred := ξ.deterministic_mark L.mark_meas
  levy q := L.levy q.1

def corrected (L : LevyKernel d ν) (y : ST d) (h : ℝ) :=
  L.b y * h + ∫ z, χ (h * L.K (y,z)) - h * χ (L.K (y,z)) ∂ν

def rate (L : LevyKernel d ν) (y : ST d) (h : ℝ) :=
  ‖L.corrected y h‖ₑ + (∫⁻ z, cutSquare (h * L.K (y,z)) ∂ν) + markSquare (L.σ y * h)

def transformed (L : LevyKernel d ν) (f : ST d → ℝ) (a : Mark d) := f a.1 * L.K a

theorem transformed_meas (L : LevyKernel d ν) (hf : Measurable f) :
    Measurable (L.transformed f) := (hf.comp measurable_fst).mul L.mark_meas

def IntegrableField (L : LevyKernel d ν) (f : ST d → ℝ) : Prop :=
  (∫⁻ y, L.rate y (f y) ∂base d) ≠ ∞

theorem admissible_iff (L : LevyKernel d ξ.ν) (W : ξ.GaussianWhite) :
    (L.model W).Admissible (deterministic f) ↔ L.IntegrableField f := by
  let _ := ξ.isProbability
  exact ⟨fun h => h.exists.choose_spec,fun h => ae_of_all _ fun _ => h⟩

theorem integrable_iff (L : LevyKernel d ξ.ν) (W : ξ.GaussianWhite) (hf : Measurable f) :
    (∃ I, (L.model W).Extension (deterministic f) I) ↔ L.IntegrableField f :=
  ((L.model W).full_daniell_criterion (ξ.deterministic_predictable hf)).trans (L.admissible_iff W)

theorem corrected_meas (L : LevyKernel d ν) [SigmaFinite ν] (hf : Measurable f) :
    Measurable (fun y => L.corrected y (f y)) := by
  have hp := L.mark_meas
  have he : Measurable (fun a : Mark d => χ (f a.1 * L.K a) - f a.1 * χ (L.K a)) :=
    (measurable_χ.comp ((hf.comp measurable_fst).mul hp)).sub
      ((hf.comp measurable_fst).mul (measurable_χ.comp hp))
  exact (L.drift_meas.mul hf).add he.stronglyMeasurable.integral_prod_right'.measurable

theorem components_iff (L : LevyKernel d ν) [SigmaFinite ν] (hf : Measurable f) :
    L.IntegrableField f ↔ Integrable (fun y => L.corrected y (f y)) (base d) ∧
      (∫⁻ a, cutSquare (L.transformed f a) ∂(base d).prod ν) ≠ ∞ ∧
      (∫⁻ y, markSquare (L.σ y * f y) ∂base d) ≠ ∞ := by
  have hm := L.corrected_meas hf
  have hj : Measurable (fun a => cutSquare (L.transformed f a)) := cutSquare_meas.comp (L.transformed_meas hf)
  rw [lintegral_prod _ hj.aemeasurable,Integrable,and_iff_right hm.aestronglyMeasurable,
    hasFiniteIntegral_def,lt_top_iff_ne_top,← and_assoc,← ENNReal.add_ne_top,← ENNReal.add_ne_top,
    ← lintegral_add_left hm.eNorm,← lintegral_add_left (show Measurable
      (fun y => ‖L.corrected y (f y)‖ₑ + ∫⁻ z, cutSquare (L.transformed f (y,z)) ∂ν)
      from hm.eNorm.add hj.lintegral_prod_right')]
  rfl

end LevyKernel
end LevyIntegration
