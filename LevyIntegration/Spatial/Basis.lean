module

public import LevyIntegration.Spatial.Random
public import LevyIntegration.Randomization.Windows

@[expose] public section

/-! # Space–time Lévy integration over a general spatial space -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

open LocalTriplet

namespace Transport

variable (T : Transport d μ) (C : LocalTriplet (ℝ × E))
    {H G : Integrand E (driver.Samples d)} {I : driver.Samples d → ℝ}
    {X : ℝ≥0 → driver.Samples d → ℝ}

/-- A deterministic triplet relative to μ, evaluated at the transported
locations. Fields are zero outside the domain of T. -/
def triplet : LocalTriplet (ST d) where
  b := C.b ∘ T.point
  σ := C.σ ∘ T.point
  jumps := ⟨C.jumps.measure.comap T.point T.point_measurable,
    fun y => C.jumps.noZero (T.point y),fun y => C.jumps.levy (T.point y)⟩
  drift_meas := C.drift_meas.comp T.point_measurable
  diffusion_meas := C.diffusion_meas.comp T.point_measurable

abbrev model := (T.triplet C).model

def IsIntegral (H : Integrand E (driver.Samples d)) (I : driver.Samples d → ℝ) : Prop :=
  Measurable[predictableSpace (noise d) E] H ∧ (T.model C).IsIntegral (T.pull H) I

def IsProcess (H : Integrand E (driver.Samples d)) (X : ℝ≥0 → driver.Samples d → ℝ) : Prop :=
  Measurable[predictableSpace (noise d) E] H ∧ (T.model C).IsProcess (T.pull H) X

def Admissible (μ : Measure (ℝ × E)) (C : LocalTriplet (ℝ × E))
    {d : ℕ} (H : Integrand E (driver.Samples d)) : Prop :=
  ∀ᵐ ω ∂driver.probabilityMeasure d, (∫⁻ y, C.rate y (H (y,ω)) ∂μ) ≠ ∞

theorem model_mass (hm : Measurable H) (ω : driver.Samples d) :
    (T.model C).mass (T.pull H) ω = ∫⁻ y, C.rate y (H (y,ω)) ∂μ := by
  simp only [model,KernelModel.mass,model_rate]
  exact T.mass C (p := Prod.fst) measurable_fst hm ω

theorem admissible_iff (hm : Measurable H) :
    (T.model C).Admissible (T.pull H) ↔ Admissible μ C H := by
  simp only [KernelModel.Admissible,Admissible,T.model_mass C hm]

theorem daniell_criterion (hp : Measurable[predictableSpace (noise d) E] H) :
    (∃ I, (T.model C).Extension (T.pull H) I) ↔ Admissible μ C H :=
  ((T.model C).full_daniell_criterion (T.pull_predictable hp)).trans
    (T.admissible_iff C (predictableSpace_iff.mp hp).1)

theorem integral_criterion (hp : Measurable[predictableSpace (noise d) E] H) :
    (∃ I, T.IsIntegral C H I) ↔ Admissible μ C H := by
  simp only [IsIntegral, hp, true_and, ← KernelModel.full_extension_iff _ (T.pull_predictable hp)]
  exact T.daniell_criterion C hp

theorem local_iff (hm : Measurable H) :
    (T.model C).LocallyAdmissible (T.pull H) ↔ ∀ t, Admissible μ C (beforeTime t H) := by
  unfold KernelModel.LocallyAdmissible
  refine forall_congr' fun t => ?_
  rw [← pull_beforeTime,T.admissible_iff C (beforeTime_measurable hm t)]

theorem process_criterion (hp : Measurable[predictableSpace (noise d) E] H) :
    (∃ X, T.IsProcess C H X ∧ Adapted (noise d).F X ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime (noise d).F τ →
        T.IsProcess C (stopped τ H) (stoppedProcess X τ)) ↔
    ∀ t, Admissible μ C (beforeTime t H) := by
  rw [← T.local_iff C (predictableSpace_iff.mp hp).1,
    ← KernelModel.full_process_criterion _ (T.pull_predictable hp)]
  simp only [IsProcess,hp,true_and,T.pull_stopped]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ =>
      forall_congr' fun hτ => and_iff_right (stopped_predictable hp hτ)

end Transport
end Spatial
end LevyIntegration
