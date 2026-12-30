module

public import LevyIntegration.Color.Continuity
public import LevyIntegration.Rules.Scaling

@[expose] public section

/-! # A small-scalar energy test for signed spatial convolution -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

/-- This criterion uses only simple predictable tests and their
convolved energies. The right side has no approximating sequence of
fields, stochastic integrals or convolution of H. -/
theorem tested_scaling_iff (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    TestedIntegrable ξ κ H ↔
      Tendsto (fun r : ℝ => testedEnergy ξ κ (r • H)) (𝓝 0) (𝓝 0) := by
  rw [← W.pure_integrable_iff_tested hk hκ hp,
    (W.colored_order_continuous 0 hk hκ).scaling_iff hp]
  constructor
  · intro ht
    apply Filter.tendsto_of_seq_tendsto
    intro r hr
    exact ((W.colored_mean_tendsto_iff 0 hk hκ (fun n => r n • H)).mp (ht.comp hr)).2
  intro ht
  apply Filter.tendsto_of_seq_tendsto
  intro r hr
  apply (W.colored_mean_tendsto_iff 0 hk hκ (fun n => r n • H)).mpr
  refine ⟨?_,ht.comp hr⟩
  simp only [zero_smul,← levyRule_mean,SimpleRule.mean_zero]
  exact tendsto_const_nhds

theorem signed_scaling_criterion (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (∃ I, (W.coloredRule a hk hκ).Extension H I) ↔ ξ.admissible (a • H) ∧
      Tendsto (fun r : ℝ => testedEnergy ξ κ (r • H)) (𝓝 0) (𝓝 0) := by
  rw [W.signed_original_criterion a hk hκ hp,W.tested_scaling_iff hk hκ hp]

end GaussianWhite
end LevyIntegration.Noise
