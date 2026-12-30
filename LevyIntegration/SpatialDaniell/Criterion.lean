module

public import LevyIntegration.SpatialDaniell.Extension

@[expose] public section

/-! # Spatial Daniell criteria on σ-finite control spaces -/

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

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

theorem Represents.mass (h : T.Represents B C p) (hp : Measurable H) (ω : Ω) :
    B.mass (T.pull H) ω = ∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ := by
  rw [← T.mass C (predictableSpace_iff.mp h.predictable).1 hp]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ T.domain
  · exact h.rate y hy _ _
  simp [T.pull_outside H hy]

theorem Represents.admissible (h : T.Represents B C p) (hp : Measurable H) :
    B.Admissible (T.pull H) ↔
      ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ) ≠ ∞ := by
  simp only [KernelModel.Admissible,h.mass hp]

theorem Represents.locally (h : T.Represents B C p) (hp : Measurable H) :
    B.LocallyAdmissible (T.pull H) ↔
      ∀ t, ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (beforeTime t H (y,ω)) ∂μ) ≠ ∞ := by
  unfold KernelModel.LocallyAdmissible
  refine forall_congr' fun t => ?_
  rw [← pull_beforeTime,h.admissible (beforeTime_measurable hp t)]

variable [SigmaFinite μ]

/-- Both approximation and the supremum defining the mean use only
finite-valued tests on the target space, with deterministic support of
finite μ-measure. No uniform bound on the local triplets is needed. -/
theorem intrinsic_criterion (h : T.Represents B C p) (hp : Measurable[predictableSpace ξ E] H) :
    T.DaniellIntegrable B H ↔
      ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ) ≠ ∞ := by
  rw [spatial_integrable_iff h hp]
  exact h.admissible (predictableSpace_iff.mp hp).1

theorem extension_criterion (h : T.Represents B C p) (hp : Measurable[predictableSpace ξ E] H) :
    (∃ I, T.Extension B H I) ↔ T.DaniellIntegrable B H := by
  refine ⟨fun ⟨_,hi⟩ => hi.integrable,fun hi => ?_⟩
  obtain ⟨I,hI⟩ := B.exists_integral (T.pull_predictable hp) ((spatial_integrable_iff h hp).mp hi)
  exact ⟨I,extension_of_integral h hp hI⟩

open LocalTriplet

variable (T : Transport d μ) (D : LocalTriplet (ℝ × E))
    {G : Integrand E (driver.Samples d)} {Z : driver.Samples d → ℝ}

theorem intrinsic_integrable_iff (hg : Measurable[predictableSpace (noise d) E] G) :
    T.DaniellIntegrable (T.model D) G ↔ Admissible μ D G :=
  (spatial_integrable_iff (T.represents_model D) hg).trans
    (T.admissible_iff D (predictableSpace_iff.mp hg).1)

theorem intrinsic_extension_iff (hg : Measurable[predictableSpace (noise d) E] G) :
    T.Extension (T.model D) G Z ↔ T.IsIntegral D G Z :=
  (spatial_extension_iff (T.represents_model D) hg).trans (and_iff_right hg).symm

theorem intrinsic_process_iff (hg : Measurable[predictableSpace (noise d) E] G) :
    (∃ X, T.IsProcess D G X ∧ Adapted (noise d).F X ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime (noise d).F τ → T.IsProcess D (stopped τ G) (stoppedProcess X τ)) ↔
    ∀ t, T.DaniellIntegrable (T.model D) (beforeTime t G) :=
  (T.process_criterion D hg).trans (forall_congr' fun t =>
    (T.intrinsic_integrable_iff D (beforeTime_predictable hg t)).symm)

end Transport
end Spatial
end LevyIntegration
