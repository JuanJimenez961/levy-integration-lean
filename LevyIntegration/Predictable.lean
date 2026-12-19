module

public import LevyIntegration.Admissible

@[expose] public section

open MeasureTheory Set
open scoped NNReal
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The time coordinate is measurable for the predictable σ-algebra. -/
theorem Noise.predictable_time (ξ : Noise d P) :
    Measurable[ξ.F.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  apply measurable_of_Ioi
  intro s
  rw [← Set.prod_univ]
  exact measurableSet_predictable_Ioi_prod (𝓕 := ξ.F) MeasurableSet.univ

end LevyIntegration
