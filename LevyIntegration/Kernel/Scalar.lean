module

public import LevyIntegration.Kernel.Extension
public import LevyIntegration.Rules.Scaling

@[expose] public section

/-! # Small scalar multiples characterize integrability for arbitrary Lévy kernels -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}

theorem admissible_iff_scaling (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.Admissible H ↔ Tendsto (fun r : ℝ => B.mean (r • H)) (𝓝 0) (𝓝 0) := by
  rw [← B.normalized_criterion hp,
    B.normalized_regular.continuous.scaling_iff (hp.div B.normalizer_pred)]
  simp only [← smul_div_assoc,normalized_mean]

theorem scaling_iff (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.DaniellIntegrable H ↔ Tendsto (fun r : ℝ => B.mean (r • H)) (𝓝 0) (𝓝 0) :=
  (B.full_integrable_iff hp).trans (B.admissible_iff_scaling hp)

end KernelModel
end LevyIntegration.Noise
