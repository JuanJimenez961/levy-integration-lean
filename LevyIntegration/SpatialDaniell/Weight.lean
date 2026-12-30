module

public import LevyIntegration.SpatialDaniell.Criterion
import LevyIntegration.Rules.Weight
public import LevyIntegration.Randomization.Weighted

@[expose] public section

/-! # A weight can be absorbed into the spatial triplets -/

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

omit m in
theorem pull_mul (T : Transport d μ) (H G : Integrand E Ω) :
    T.pull (H*G) = T.pull H * T.pull G := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [Pi.mul_apply,T.pull_inside _ hy,T.pull_inside _ hy,T.pull_inside _ hy]; rfl
  simp [T.pull_outside _ hy]

theorem Represents.weighted (h : T.Represents B C p) (hp : Measurable[predictableSpace ξ E] H) :
    T.Represents (B.weighted (T.pull_predictable hp)) C.weighted (fun q => (p q,H q)) := by
  refine ⟨h.predictable.prodMk hp,?_,?_,?_,?_⟩
  · intro y hy ω a
    rw [KernelModel.weighted_rate,h.rate y hy,T.pull_inside _ hy,LocalTriplet.weighted_rate]
  · intro y hy ω
    change B.σ (y,ω) * T.pull H (y,ω) = _
    rw [h.diffusion y hy,T.pull_inside _ hy]
    rfl
  · intro y hy ω f hf h0
    let x := H (T.point y,ω)
    change (∫⁻ z, f (T.pull H (y,ω) * B.K ω (y,z)) ∂ξ.ν) =
      ∫⁻ z, f z ∂C.jumps.scaled.measure (p (T.point y,ω),x)
    rw [T.pull_inside _ hy,C.jumps.scaled_lintegral _ x hf h0]
    exact h.marks y hy ω (fun z => f (x*z))
      (hf.comp (measurable_const.mul measurable_id)) (by simpa using h0)
  intro y hy ω a
  rw [KernelModel.weighted_drift,h.drift y hy,T.pull_inside _ hy,LocalTriplet.weighted_corrected]

theorem weighted_integral (T : Transport d μ) (B : ξ.KernelModel)
    (hp : Measurable[predictableSpace ξ E] H) (hg : Measurable[predictableSpace ξ E] G) :
    (B.weighted (T.pull_predictable hp)).IsIntegral (T.pull G) I ↔
      B.IsIntegral (T.pull (G*H)) I := by
  rw [KernelModel.weighted_integral _ _ (T.pull_predictable hg),pull_mul]

theorem weighted_process (T : Transport d μ) (B : ξ.KernelModel)
    (hp : Measurable[predictableSpace ξ E] H) (hg : Measurable[predictableSpace ξ E] G) :
    (B.weighted (T.pull_predictable hp)).IsProcess (T.pull G) X ↔
      B.IsProcess (T.pull (G*H)) X := by
  rw [KernelModel.weighted_process _ _ (T.pull_predictable hg),pull_mul]

variable [SigmaFinite μ]

theorem associativity (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hg : Measurable[predictableSpace ξ E] G) :
    T.Extension (B.weighted (T.pull_predictable hp)) G I ↔ T.Extension B (G*H) I := by
  rw [spatial_extension_iff (h.weighted hp) hg,spatial_extension_iff h (hg.mul hp),
    T.weighted_integral B hp hg]

theorem weighted_integrable_iff (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hg : Measurable[predictableSpace ξ E] G) :
    T.DaniellIntegrable (B.weighted (T.pull_predictable hp)) G ↔
      T.DaniellIntegrable B (G*H) := by
  rw [← extension_criterion (h.weighted hp) hg,← extension_criterion h (hg.mul hp)]
  exact exists_congr fun _ => associativity h hp hg

theorem weighted_mean (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (G : Integrand E Ω) :
    T.mean (B.weighted (T.pull_predictable hp)) G = T.mean B (G*H) := by
  apply le_antisymm
  · refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I =>
      iSup_le fun hi => mean_bound h (hs.1.mul hp)
        ((T.weighted_integral B hp hs.1).mp hi) fun q => ?_
    simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb q) (abs_nonneg _)
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I => iSup_le fun hi => ?_
  obtain ⟨he,hb'⟩ := SimpleRule.divide_test hb
  exact mean_bound (h.weighted hp) (hs.1.div hp)
    ((T.weighted_integral B hp (hs.1.div hp)).mpr (by rw [he]; exact hi)) hb'

end Transport
end Spatial
end LevyIntegration
