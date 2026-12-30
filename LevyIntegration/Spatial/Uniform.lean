module

public import LevyIntegration.Spatial.Intervals
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public section

/-! # A Lebesgue representation of s-finite kernels -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

theorem sample_real (κ : Kernel α ℝ) [IsSFiniteKernel κ] :
    ∃ g : α → ℝ → ℝ, Measurable (uncurry g) ∧
      ∀ x s, MeasurableSet s → 0 ∉ s → volume (g x ⁻¹' s) = κ x s := by
  let ks := Randomization.unitBlock κ.seq
  have hm (n : ℕ) : IsMarkovKernel (ks n) :=
    unitBlock_markov _ (fun _ x => measure_ne_top _ _) _
  choose f hf hf' using fun n => (ks n).exists_measurable_map_eq_unitInterval
  let v := place_embedding.invFun
  let g := fun x z => (range place).indicator (fun u => f (v u).1 x (v u).2) z
  have hg : Measurable (uncurry g) := by
    have he : uncurry g = (Prod.snd ⁻¹' range place).indicator
        (uncurry (fun x z => f (v z).1 x (v z).2)) := by
      funext p
      by_cases h : p.2 ∈ range place <;> simp [g,uncurry,h]
    rw [he]
    exact (combine_measurable hf place_embedding.measurable_invFun).indicator
      (measurable_snd place_embedding.measurableSet_range)
  refine ⟨g,hg,fun x s hs hz => ?_⟩
  have hx : Measurable (g x) := hg.comp (measurable_prodMk_left (x := x))
  have hd : g x ⁻¹' s ⊆ range place := by
    intro z h
    by_contra he
    exact hz ((indicator_of_notMem he _ : g x z = 0) ▸ (show g x z ∈ s from h))
  have law : ∑' n, ks n x s = κ x s := by
    refine (sum_unitBlock κ.seq x hz).trans ?_
    rw [← Measure.sum_apply (fun n => κ.seq n x) hs,Kernel.measure_sum_seq]
  rw [← inter_eq_self_of_subset_left hd,intervals_apply (hx hs),← law]
  refine tsum_congr fun n => ?_
  have hm' : Measurable (f n x) := (hf n).comp (measurable_prodMk_left (x := x))
  rw [← hf' n x,Measure.map_apply hm' hs]
  refine congrArg volume (Set.ext fun u => ?_)
  change g x (place (n,u)) ∈ s ↔ f n x u ∈ s
  rw [show g x (place (n,u)) = f n x u by
    unfold g v
    rw [indicator_of_mem (mem_range_self _),place_embedding.leftInverse_invFun]]

/-- Atoms in the target are allowed. The domain removes the unused part
of each interval and depends measurably on the parameter. -/
theorem sample_space [Nonempty E] [StandardBorelSpace E]
    (κ : Kernel α E) [IsSFiniteKernel κ] :
    ∃ (A : Set (α × ℝ)) (g : α × ℝ → E), MeasurableSet A ∧ Measurable g ∧
      ∀ x, MeasurePreserving (fun z => g (x,z)) (volume.restrict (Prod.mk x ⁻¹' A)) (κ x) := by
  let e := fun y : E => Real.sigmoid (embeddingReal E y)
  have he : MeasurableEmbedding e :=
    unitInterval.measurableEmbedding_coe.comp (measurableEmbedding_sigmoid_comp_embeddingReal E)
  obtain ⟨f,hf,hl⟩ := sample_real (κ.map e)
  let A := uncurry f ⁻¹' range e
  let g := he.invFun ∘ uncurry f
  have hg : Measurable g := he.measurable_invFun.comp hf
  refine ⟨A,g,hf he.measurableSet_range,hg,fun x => ?_⟩
  have h : Measurable (fun z => g (x,z)) := hg.comp measurable_prodMk_left
  refine ⟨h,Measure.ext fun s hs => ?_⟩
  have hz : 0 ∉ e '' s := by
    rintro ⟨y,_,hy⟩
    exact (Real.sigmoid_pos _).ne' hy
  have hpre : (fun z => g (x,z)) ⁻¹' s ∩ Prod.mk x ⁻¹' A = f x ⁻¹' (e '' s) := by
    ext z
    change he.invFun (f x z) ∈ s ∧ f x z ∈ range e ↔ f x z ∈ e '' s
    constructor
    · rintro ⟨hu,y,hy⟩
      rw [← hy,he.leftInverse_invFun] at hu
      exact ⟨y,hu,hy⟩
    rintro ⟨y,hy,hz'⟩
    rw [← hz',he.leftInverse_invFun]
    exact ⟨hy,mem_range_self _⟩
  rw [Measure.map_apply h hs,Measure.restrict_apply (h hs),hpre,hl x _ (he.measurableSet_image' hs) hz,
    Kernel.map_apply' _ he.measurable x (he.measurableSet_image' hs),preimage_image_eq _ he.injective]

end Spatial
end LevyIntegration
