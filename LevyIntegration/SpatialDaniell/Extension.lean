module

public import LevyIntegration.SpatialDaniell.Lower

@[expose] public section

/-! # Closure of the spatial simple tests in their own Daniell mean -/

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

def DaniellIntegrable (T : Transport d μ) (B : ξ.KernelModel) (H : Integrand E Ω) : Prop :=
  ∃ S : ℕ → Integrand E Ω, (∀ n, T.Test B (S n)) ∧
    Tendsto (fun n => T.mean B (H-S n)) atTop (𝓝 0)

def Extension (T : Transport d μ) (B : ξ.KernelModel) (H : Integrand E Ω) (I : Ω → ℝ) : Prop :=
  ∃ (S : ℕ → Integrand E Ω) (Z : ℕ → Ω → ℝ), (∀ n, Simple μ ξ (S n)) ∧
    (∀ n, B.IsIntegral (T.pull (S n)) (Z n)) ∧
    Tendsto (fun n => T.mean B (H-S n)) atTop (𝓝 0) ∧ TendstoInMeasure P Z atTop I

theorem Extension.integrable (hi : T.Extension B H I) : T.DaniellIntegrable B H := by
  obtain ⟨S,_,hs,hz,hm,_⟩ := hi
  exact ⟨S,fun n => ⟨hs n,(hz n).admissible⟩,hm⟩

variable [SigmaFinite μ] {F : ℕ → Integrand E Ω}

theorem mean_iff_cap (h : T.Represents B C p) (hf : ∀ n, Measurable[predictableSpace ξ E] (F n)) :
    Tendsto (fun n => T.mean B (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => B.cap (T.pull (F n))) atTop (𝓝 0) := by
  refine ⟨fun hu => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (KernelModel.reverseBound_limit hu) (fun _ => bot_le) (fun n => cap_le h (hf n)),?_⟩
  intro hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((B.mean_iff_cap fun n => T.pull_predictable (hf n)).mpr hu)
    (fun _ => bot_le) (fun _ => T.mean_le B _)

theorem extension_of_integral (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hi : B.IsIntegral (T.pull H) I) :
    T.Extension B H I := by
  obtain ⟨S,hs,_,he,ht⟩ := approximation h hp
  choose Z hz using fun n => B.exists_integral (T.pull_predictable (hs n).1.1) (hs n).2
  have hl : Tendsto (fun n => B.cap (T.pull H-T.pull (S n))) atTop (𝓝 0) := by
    refine hi.admissible.cap_limit (fun n => hi.predictable.sub (hz n).predictable) ?_
      (fun z => by simpa using (tendsto_const_nhds (x := T.pull H z)).sub (T.pull_limit ht z))
    intro n
    rw [← pull_sub]
    exact T.pull_mono (G := H-S n) (he n)
  refine ⟨S,Z,fun n => (hs n).1,hz,
    (mean_iff_cap h (fun n => hp.sub (hs n).1.1)).mpr ?_,hi.tendsto_of_cap hz hl⟩
  simpa only [pull_sub] using hl

theorem extension_transport (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hi : T.Extension B H I) :
    B.Extension (T.pull H) I := by
  obtain ⟨S,Z,hs,hz,hm,ht⟩ := hi
  refine ⟨fun n => T.pull (S n),Z,fun n => T.pull_simple (hs n),hz,
    (B.mean_iff_cap fun n => (T.pull_predictable hp).sub (hz n).predictable).mpr ?_,ht⟩
  simpa only [pull_sub] using (mean_iff_cap h (fun n => hp.sub (hs n).1)).mp hm

theorem spatial_extension_iff (h : T.Represents B C p) (hp : Measurable[predictableSpace ξ E] H) :
    T.Extension B H I ↔ B.IsIntegral (T.pull H) I :=
  ⟨fun hi => (B.full_extension_iff (T.pull_predictable hp)).mp (extension_transport h hp hi),
    extension_of_integral h hp⟩

theorem spatial_integrable_iff (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) :
    T.DaniellIntegrable B H ↔ B.Admissible (T.pull H) := by
  constructor
  · rintro ⟨S,hs,hm⟩
    apply B.closed (T.pull_predictable hp) (fun n => T.pull_predictable (hs n).1.1)
      (fun n => (hs n).2)
    refine (B.mean_iff_cap (fun n => (T.pull_predictable hp).sub
      (T.pull_predictable (hs n).1.1))).mpr ?_
    simpa only [pull_sub] using (mean_iff_cap h (fun n => hp.sub (hs n).1.1)).mp hm
  intro ha
  obtain ⟨I,hi⟩ := B.exists_integral (T.pull_predictable hp) ha
  exact (extension_of_integral h hp hi).integrable

end Transport
end Spatial
end LevyIntegration
