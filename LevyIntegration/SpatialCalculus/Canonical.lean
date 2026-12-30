module

public import LevyIntegration.SpatialCalculus.Characteristics
public import LevyIntegration.SpatialCalculus.Exponential
public import LevyIntegration.SpatialCalculus.Ito

@[expose] public section

/-! # Characteristics and calculus on the canonical space -/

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

variable {T : Transport d μ} {C : LocalTriplet (ℝ × E)}
    {H G : Integrand E (driver.Samples d)} {I J : driver.Samples d → ℝ}
    {X Y : ℝ≥0 → driver.Samples d → ℝ}

open GaussianWhite Ito
variable {κ : Kernel ℝ E} {ι : Type*} [Fintype ι] {F : ι → Integrand E (driver.Samples d)}
    {V : ι → ℝ≥0 → driver.Samples d → ℝ} {f : (ι → ℝ) → ℝ}

theorem characteristics (hv : ∀ i, T.IsProcess C (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun t => V i t ω)) :
    ∃ M, (noise d).HasCharacteristics V (fun i => driftProcess μ C Prod.fst (F i))
        (fun i j => covariance μ C Prod.fst (F i) (F j)) M ∧
      ∀ φ, (noise d).PredictableTest φ → ∀ ω,
        (∫⁻ q, φ ((q.1,ω),q.2) ∂M ω) =
          ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω)*z) ∂C.jumps.measure y ∂μ :=
  (T.represents_model C).characteristics (fun i => (hv i).1) (fun i => (hv i).2) hr

theorem ito_of_fields [DecidableEq ι] (hk : T.Fiberwise κ)
    (hp : ∀ i, Measurable[predictableSpace (noise d) E] (F i))
    (ha : ∀ i t, Admissible μ C (beforeTime t (F i))) (hf : ContDiff ℝ 2 f) :
    ∃ V Z, (∀ i, T.IsProcess C (F i) (V i) ∧ ∀ ω, IsCadlag (fun t => V i t ω)) ∧
      T.IsProcess C (gradient V f F) Z ∧ (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂driver.probabilityMeasure d, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity κ C Prod.fst F ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (covariationDensity κ C Prod.fst F ω) (realPath Z ω) t := by
  obtain ⟨V,Z,hv,hg,hz,hc,he⟩ := (T.represents_model C).ito_of_fields hk hp ha hf
  exact ⟨V,Z,fun i => ⟨⟨hp i,(hv i).1⟩,(hv i).2⟩,⟨hg,hz⟩,hc,he⟩

open Exponential

structure SolvesExponential (T : Transport d μ) (C : LocalTriplet (ℝ × E))
    (H : Integrand E (driver.Samples d)) (Y : ℝ≥0 → driver.Samples d → ℝ) : Prop where
  equation : T.IsProcess C (lag E Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun t => Y t ω)

omit [Fintype ι] in
theorem exists_unique_doleansDade (T : Transport d μ)
    (hp : Measurable[predictableSpace (noise d) E] H) (ha : ∀ t, Admissible μ C (beforeTime t H)) :
    ∃ X Y, T.IsProcess C H X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      T.SolvesExponential C H Y ∧
      (∀ᵐ ω ∂driver.probabilityMeasure d, IsCadlag (fun t => Y t ω)) ∧
      (∀ Z, T.SolvesExponential C H Z → ∀ᵐ ω ∂driver.probabilityMeasure d, ∀ t, Z t ω = Y t ω) ∧
      ∀ᵐ ω ∂driver.probabilityMeasure d, ∀ t : ℝ≥0,
        let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
        Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
        Multipliable (fun s => ddFactor (j s)) ∧
        Y t ω = Real.exp (X t ω - covariance μ C Prod.fst H H t ω / 2) * ∏' s, ddFactor (j s) ∧
        (Y t ω = 0 ↔ ∃ s, j s = -1) := by
  obtain ⟨X,Y,hx,hc,hm,hy,hr,hu,he⟩ := (T.represents_model C).exists_unique_doleansDade hp ha
  exact ⟨X,Y,⟨hp,hx⟩,hc,⟨⟨hm,hy⟩,hr.mono fun _ h => h.isRightContinuous⟩,hr,
    fun Z hz => hu Z hz.equation.2 hz.right,he⟩

end Transport
end Spatial
end LevyIntegration
