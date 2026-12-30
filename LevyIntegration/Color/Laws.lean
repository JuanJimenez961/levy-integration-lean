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

theorem colored_local (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    (W.coloredRule a hk hκ).Local := by
  intro S _ Z hv A ha hz
  obtain ⟨I,J,hi,hj,rfl⟩ := hv
  have h1 := ξ.jump_laws.locality hi ξ.jump_laws.zero ha (fun ω hw y => by
    simp only [Pi.smul_apply,hz ω hw y,smul_zero,Pi.zero_apply])
  have h2 := W.laws.locality hj W.laws.zero ha (fun ω hw y => by
    simp [color,spatial,hz ω hw])
  simpa only [add_zero] using h1.add h2

theorem colored_laws (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    ξ.IntegralLaws (W.coloredRule a hk hκ).Integral :=
  SimpleRule.laws (W.colored_order_continuous a hk hκ) (W.colored_local a hk hκ)
    (fun hp hg hi hb => W.colored_of_pathDominated a hk hκ hp hg hi hb)

end GaussianWhite
end LevyIntegration.Noise
