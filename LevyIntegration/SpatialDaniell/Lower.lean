module

public import LevyIntegration.SpatialDaniell.Variation
public import LevyIntegration.Kernel.Lower

@[expose] public section

/-! # Recover the corrected drift and the full integrability condition -/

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

open KernelModel

/-- The sign is selected after applying the truncation correction. -/
def oriented (C : LocalTriplet α) (p : (ℝ × E) × Ω → α)
    (H : Integrand E Ω) : Integrand E Ω :=
  fun q => if 0 ≤ C.corrected (p q) (H q) then H q else -H q

theorem oriented_predictable (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) :
    Measurable[predictableSpace ξ E] (oriented C p H) := by
  have hm : Measurable[predictableSpace ξ E] (fun q => C.corrected (p q) (H q)) := by
    change Measurable[predictableSpace ξ E] (uncurry C.corrected ∘ fun q => (p q,H q))
    exact C.corrected_measurable.comp (h.predictable.prodMk hp)
  exact Measurable.ite (measurableSet_le measurable_const hm) hp hp.neg

omit m [MeasurableSpace E] in
theorem oriented_dom (C : LocalTriplet α) (p : (ℝ × E) × Ω → α) (H : Integrand E Ω)
    (q : (ℝ × E) × Ω) : |oriented C p H q| ≤ |H q| := by
  unfold oriented
  split <;> simp

theorem pull_oriented (h : T.Represents B C p) (H : Integrand E Ω) :
    T.pull (oriented C p H) = B.orient (T.pull H) := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · simp only [orient,KernelModel.drift,T.pull_inside _ hy,h.drift y hy,oriented]
  simp [orient,T.pull_outside _ hy]

variable [SigmaFinite μ]

theorem cap_le_of_admissible (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (ha : B.Admissible (T.pull H)) :
    B.cap (T.pull H) ≤ reverseBound (T.mean B H) := by
  have hv := variation_bound h hp ha
  have hb := T.pull_predictable hp
  have ho := oriented_predictable h hp
  have hl := oriented_dom C p H
  have hvo := variation_bound h ho (ha.mono (T.pull_mono hl))
  have hvo' : B.VariationBound (B.orient (T.pull H)) (T.mean B H) := by
    rw [← pull_oriented h]
    exact fun t ht => (hvo t ht).trans (mul_le_mul' le_rfl (T.mean_mono B hl))
  refine (B.cap_split hb).trans (add_le_add (add_le_add (hvo'.drift hb ha ?_ ?_)
    (hv.jump hb ha.locally)) (hv.gaussian hb ha.locally))
  · rw [← pull_oriented h]
    exact T.pull_predictable ho
  rw [← pull_oriented h]
  exact fun _ hi => mean_bound h ho hi hl

theorem cap_le (h : T.Represents B C p) (hp : Measurable[predictableSpace ξ E] H) :
    B.cap (T.pull H) ≤ reverseBound (T.mean B H) := by
  obtain ⟨S,hs,hb,_,ht⟩ := approximation h hp
  refine (B.cap_fatou (fun n => T.pull_predictable (hs n).1.1) (fun n => T.pull_mono (hb n))
    (T.pull_limit ht)).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently)
  exact (cap_le_of_admissible h (hs n).1.1 (hs n).2).trans
    (reverseBound_mono (T.mean_mono B (hb n)))

end Transport
end Spatial
end LevyIntegration
