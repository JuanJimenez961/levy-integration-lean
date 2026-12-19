module

public import LevyIntegration.Linearity
public import LevyIntegration.LocalMoment

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The characteristic truncation integral respects subtraction. -/
theorem Noise.linear (ξ : Noise d P) : ξ.Linear :=
  ξ.linear_of_isometry ξ.isometry

end LevyIntegration
