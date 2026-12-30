module

public import LevyIntegration.Color.Product
public import LevyIntegration.Rules.Laws

@[expose] public section

/-! # The signed original-field rule satisfies the stochastic calculus laws -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem colored_laws (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    ξ.IntegralLaws (W.coloredRule a hk hκ).Integral :=
  SimpleRule.integral_laws (W.colored_order_continuous a hk hκ) (W.colored_local a hk hκ)

end GaussianWhite
end LevyIntegration.Noise
