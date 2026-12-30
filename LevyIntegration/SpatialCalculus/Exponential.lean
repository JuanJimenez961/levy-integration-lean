module

public import LevyIntegration.SpatialCalculus.Gradient
public import LevyIntegration.SpatialDaniell.Laws

@[expose] public section

/-! # Signed stochastic exponentials for predictable spatial triplets -/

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

open Exponential

/-- Joint existence, product formula and pathwise uniqueness. The solution
class requires the integral equation at each fixed time and right continuity. -/
theorem Represents.exists_unique_doleansDade (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H)
    (ha : ∀ t, ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (beforeTime t H (y,ω)) ∂μ) ≠ ∞) :
    ∃ X Y, B.IsProcess (T.pull H) X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      Measurable[predictableSpace ξ E] (lag E Y * H) ∧
      B.IsProcess (T.pull (lag E Y * H)) (fun t ω => Y t ω - 1) ∧
      (∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) ∧
      (∀ Z : ℝ≥0 → Ω → ℝ, B.IsProcess (T.pull (lag E Z * H)) (fun t ω => Z t ω - 1) →
        (∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) → ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
        Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
        Multipliable (fun s => ddFactor (j s)) ∧
        Y t ω = Real.exp (X t ω - covariance μ C p H H t ω / 2) * ∏' s, ddFactor (j s) ∧
        (Y t ω = 0 ↔ ∃ s, j s = -1) := by
  have hm := (predictableSpace_iff.mp hp).1
  obtain ⟨X,hx,hc,hy,hu⟩ := B.exists_unique_doleansDade (T.pull_predictable hp)
    ((h.locally hm).mpr ha)
  let Y := B.doleansDade (T.pull H) X
  have he : B.IsProcess (T.pull (lag E Y * H)) (fun t ω => Y t ω - 1) := by
    rw [pull_lag_mul]
    exact hy.equation
  have ha' : Adapted ξ.F Y := by
    intro t
    have e : Y t = (fun ω => Y t ω - 1) + (fun _ => 1) := by
      funext ω
      simp
    rw [e]
    exact (he.adapted t).add measurable_const
  refine ⟨X,Y,hx,hc,(lag_predictable ha').mul hp,he,?_,?_,?_⟩
  · have hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω - 1) :=
      hy.right.mono fun ω hω => hω.sub (continuous_const.isRightContinuous)
    filter_upwards [he.cadlag hr] with ω hω
    simpa only [Pi.add_def,sub_add_cancel] using hω.add
      (show IsCadlag (fun _ : ℝ≥0 => (1:ℝ)) from continuous_const.isCadlag)
  · intro Z hz hr
    rw [pull_lag_mul] at hz
    exact hu Z ⟨hz,hr⟩
  have e := hx.doleansDade_formula (ae_of_all _ fun ω => (hc ω).isRightContinuous)
  rw [h.bracket hm hm] at e
  exact e

end Transport
end Spatial
end LevyIntegration
