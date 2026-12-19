module

public import LevyIntegration.Scalar

@[expose] public section

/-!
# Centered Poisson integrals for integrable predictable functions
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def Noise.centered (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω) : ℝ :=
  (∫ a, R ω a ∂ξ.N ω) - ∫ a, R ω a ∂ξ.intensity

/-- The upper bound in the second moment isometry. -/
def Noise.Isometry (ξ : Noise d P) : Prop :=
  ∀ {R : MarkField d Ω}, ξ.RealPredictable R →
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ →
    (∫⁻ ω, ‖ξ.centered R ω‖ₑ ^ (2:ℝ) ∂P) ≤
      ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P

end LevyIntegration
