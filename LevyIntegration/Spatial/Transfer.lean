module

public import LevyIntegration.Spatial.Fields

@[expose] public section

/-! # Change of variables on the active domain -/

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

theorem extend_eq {β : Type*} [Zero β] {g : ST d → β} {f : ℝ × E → β}
    (he : ∀ y ∈ T.domain, g y = f (T.point y)) (hz : ∀ y ∉ T.domain, g y = 0) :
    g = T.domain.indicator (f ∘ T.point) := by
  funext y
  by_cases h : y ∈ T.domain
  · rw [indicator_of_mem h]; exact he y h
  rw [indicator_of_notMem h]; exact hz y h

theorem lintegral {g : ST d → ℝ≥0∞} {f : ℝ × E → ℝ≥0∞}
    (hf : Measurable f) (he : ∀ y ∈ T.domain, g y = f (T.point y))
    (hz : ∀ y ∉ T.domain, g y = 0) :
    (∫⁻ y, g y ∂base d) = ∫⁻ y, f y ∂μ := by
  rw [T.extend_eq he hz,lintegral_indicator T.measurable]
  have h := lintegral_map (μ := (base d).restrict T.domain) hf T.point_measurable
  rw [show ((base d).restrict T.domain).map T.point = μ from T.preserving.map_eq] at h
  exact h.symm

theorem integral {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {g : ST d → β} {f : ℝ × E → β} (hf : Measurable f)
    (he : ∀ y ∈ T.domain, g y = f (T.point y)) (hz : ∀ y ∉ T.domain, g y = 0) :
    (∫ y, g y ∂base d) = ∫ y, f y ∂μ := by
  rw [T.extend_eq he hz,integral_indicator T.measurable]
  have h := integral_map (μ := (base d).restrict T.domain) T.point_measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [show ((base d).restrict T.domain).map T.point = μ from T.preserving.map_eq] at h
  exact h.symm

omit m in
theorem pull_inside (H : Integrand E Ω) {y : ST d} (hy : y ∈ T.domain) (ω : Ω) :
    T.pull H (y,ω) = H (T.point y,ω) := by rw [pull_apply,indicator_of_mem hy]

omit m in
theorem pull_outside (H : Integrand E Ω) {y : ST d} (hy : y ∉ T.domain) (ω : Ω) :
    T.pull H (y,ω) = 0 := by rw [pull_apply,indicator_of_notMem hy]

theorem mass (C : LocalTriplet α) (hp : Measurable p) (hh : Measurable H) (ω : Ω) :
    (∫⁻ y, C.rate (T.parameter p (y,ω)) (T.pull H (y,ω)) ∂base d) =
      ∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ := by
  apply T.lintegral
  · change Measurable (uncurry C.rate ∘ (fun y => (p (y,ω),H (y,ω))))
    exact C.rate_measurable.comp ((hp.prodMk hh).comp (measurable_prodMk_right (y := ω)))
  · intro y hy
    rw [T.pull_inside H hy]; rfl
  intro y hy
  rw [T.pull_outside H hy,LocalTriplet.rate_zero]

end Transport
end Spatial
end LevyIntegration
