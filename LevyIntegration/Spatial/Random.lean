module

public import LevyIntegration.Spatial.Transfer
public import LevyIntegration.Randomization.Characteristics

@[expose] public section

/-! # The Daniell criterion and stopped process for spatially varying predictable triplets -/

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

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable (T : Transport d μ)

variable (C : LocalTriplet α) (W : ξ.GaussianWhite) (hν : ξ.ν = reference)
    (hp : Measurable[predictableSpace ξ E] p)

def randomModel := C.predictableModel W hν (T.parameter_predictable hp)

theorem random_mass (hH : Measurable H) (ω : Ω) :
    (T.randomModel C W hν hp).mass (T.pull H) ω =
      ∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ := by
  simp only [randomModel,KernelModel.mass,LocalTriplet.predictable_rate]
  exact T.mass C (predictableSpace_iff.mp hp).1 hH ω

theorem random_daniell_criterion (hH : Measurable[predictableSpace ξ E] H) :
    (∃ I, (T.randomModel C W hν hp).Extension (T.pull H) I) ↔
    ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ) ≠ ∞ := by
  rw [KernelModel.full_daniell_criterion _ (T.pull_predictable hH)]
  simp only [KernelModel.Admissible,T.random_mass C W hν hp (predictableSpace_iff.mp hH).1]

theorem beforeTime_measurable (hh : Measurable H) (t : ℝ≥0) : Measurable (beforeTime t H) :=
  hh.indicator ((measurableSet_lt measurable_const measurable_fst.fst).inter
    (measurableSet_le measurable_fst.fst measurable_const))

theorem random_process_criterion (hH : Measurable[predictableSpace ξ E] H) :
    (∃ X, (T.randomModel C W hν hp).IsProcess (T.pull H) X ∧ Adapted ξ.F X ∧
      (∀ ω, X 0 ω = 0) ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧ ∀ τ, IsStoppingTime ξ.F τ →
        (T.randomModel C W hν hp).IsProcess (T.pull (stopped τ H)) (stoppedProcess X τ)) ↔
    ∀ t, ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (beforeTime t H (y,ω)) ∂μ) ≠ ∞ := by
  simp only [T.pull_stopped]
  rw [KernelModel.full_process_criterion _ (T.pull_predictable hH)]
  unfold KernelModel.LocallyAdmissible
  refine forall_congr' fun t => ?_
  rw [← T.pull_beforeTime]
  simp only [KernelModel.Admissible,T.random_mass C W hν hp
    (beforeTime_measurable (predictableSpace_iff.mp hH).1 t)]

end Transport
end Spatial
end LevyIntegration
