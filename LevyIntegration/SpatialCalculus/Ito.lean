module

public import LevyIntegration.SpatialCalculus.Gradient
public import LevyIntegration.SpatialDaniell.Laws

@[expose] public section

/-! # Jacod–Shiryaev formula with a spatial control kernel -/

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

open GaussianWhite Ito
variable {κ : Kernel ℝ E}
variable {ι : Type*} [Fintype ι] {F : ι → Integrand E Ω} {V : ι → ℝ≥0 → Ω → ℝ}

variable [DecidableEq ι] {f : (ι → ℝ) → ℝ}

/-- The field hypotheses use only the local triplet and the given measure.
The covariance in the Hessian term is evaluated against the spatial kernel. -/
theorem Represents.ito_of_fields (h : T.Represents B C p) (hk : T.Fiberwise κ)
    (hp : ∀ i, Measurable[predictableSpace ξ E] (F i))
    (ha : ∀ i t, ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (beforeTime t (F i) (y,ω)) ∂μ) ≠ ∞)
    (hf : ContDiff ℝ 2 f) :
    ∃ V Z, (∀ i, B.IsProcess (T.pull (F i)) (V i) ∧ ∀ ω, IsCadlag (fun t => V i t ω)) ∧
      Measurable[predictableSpace ξ E] (gradient V f F) ∧
      B.IsProcess (T.pull (gradient V f F)) Z ∧ (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity κ C p F ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (covariationDensity κ C p F ω) (realPath Z ω) t := by
  have hm i := (predictableSpace_iff.mp (hp i)).1
  obtain ⟨V,Z,hv,hz,hc,he⟩ := B.ito_of_fields (fun i => T.pull_predictable (hp i))
    (fun i => (h.locally (hm i)).mpr (ha i)) hf
  have hg := gradient_predictable hp (fun i => (hv i).1.adapted)
    (hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  rw [h.density hk hm] at he
  exact ⟨V,Z,hv,hg,by rw [pull_gradient]; exact hz,hc,he⟩

end Transport
end Spatial
end LevyIntegration
