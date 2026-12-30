module

public import LevyIntegration.SpatialDaniell.Linear
public import LevyIntegration.Kernel.Scalar

@[expose] public section

/-! # Scalar characterization in the intrinsic spatial mean -/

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

variable [SigmaFinite μ]

theorem scaling_iff (h : T.Represents B C p) (hp : Measurable[predictableSpace ξ E] H) :
    T.DaniellIntegrable B H ↔ Tendsto (fun r : ℝ => T.mean B (r • H)) (𝓝 0) (𝓝 0) := by
  rw [spatial_integrable_iff h hp,B.admissible_iff_scaling (T.pull_predictable hp)]
  refine ⟨fun ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun r => ?_),fun ht => ?_⟩
  · simpa only [pull_smul] using T.mean_le B (r • H)
  apply Filter.tendsto_of_seq_tendsto
  intro r hr
  have hf n : Measurable[predictableSpace ξ E] (r n • H) := measurable_const.mul hp
  have hu := (mean_iff_cap h hf).mp (ht.comp hr)
  simpa only [pull_smul,Function.comp_def] using
    (B.mean_iff_cap fun n => T.pull_predictable (hf n)).mpr hu

open LocalTriplet

theorem intrinsic_scaling_iff (T : Transport d μ) (C : LocalTriplet (ℝ × E))
    {F : Integrand E (driver.Samples d)} (hp : Measurable[predictableSpace (noise d) E] F) :
    Admissible μ C F ↔ Tendsto (fun r : ℝ => T.mean (T.model C) (r • F)) (𝓝 0) (𝓝 0) :=
  (T.intrinsic_integrable_iff C hp).symm.trans (scaling_iff (T.represents_model C) hp)

end Transport
end Spatial
end LevyIntegration
