module

public import LevyIntegration.Projection.Branch
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import all Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

/-! # Universal measurability of analytic sets

For each prefix, take a measurable hull of the image of its cylinder.
Almost surely that hull lies in the closure of the image and is covered by
the hulls of the children. A single countable family of representatives
suffices to enforce these facts for all cylinders simultaneously.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Projection

open PiNat

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem hull_minimal {s t : Set α} (hs : s ⊆ t) (ht : MeasurableSet t) :
    toMeasurable μ s ≤ᵐ[μ] t := by
  rw [ae_subset,sdiff_eq,Measure.measure_toMeasurable_inter_of_sfinite ht.compl,
    ← sdiff_eq,sdiff_eq_empty.mpr hs,measure_empty]

variable [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]

omit [T2Space α] in
private theorem hull_step (f : Seq → α) (x : Seq) (n : ℕ) :
    ∀ᵐ y ∂μ, y ∈ toMeasurable μ (f '' cylinder x n) →
      y ∈ closure (f '' cylinder x n) ∧
        ∃ z ∈ cylinder x n, y ∈ toMeasurable μ (f '' cylinder z (n+1)) := by
  let M k := toMeasurable μ (f '' cylinder (update x n k) (n+1))
  have hs : f '' cylinder x n ⊆ ⋃ k, M k := by
    rw [← iUnion_cylinder_update x n,image_iUnion]
    exact iUnion_mono fun _ => subset_toMeasurable _ _
  filter_upwards [hull_minimal (s := f '' cylinder x n) subset_closure isClosed_closure.measurableSet,
    hull_minimal hs (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _)]
    with y hy hz
  intro hw
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hz hw)
  exact ⟨hy hw,_,update_mem_cylinder x n k,hk⟩

theorem range_measurable {f : Seq → α} (hf : Continuous f) :
    NullMeasurableSet (range f) μ := by
  apply (measurableSet_toMeasurable μ (range f)).nullMeasurableSet.congr
  have h k n := hull_step (μ := μ) f (denseSeq Seq k) n
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (h k)] with y hy
  refine ⟨?_,fun hy => subset_toMeasurable _ _ hy⟩
  intro h0
  let p (x : Seq) n := y ∈ toMeasurable μ (f '' cylinder x n)
  have he (x : Seq) (n : ℕ) : p x n → y ∈ closure (f '' cylinder x n) ∧
      ∃ z ∈ cylinder x n, p z (n+1) := by
    obtain ⟨k,hk⟩ := (denseRange_denseSeq Seq).exists_mem_open
      (isOpen_cylinder _ x n) ⟨x,self_mem_cylinder _ _⟩
    specialize hy k n
    rw [mem_cylinder_iff_eq.mp hk] at hy
    exact hy
  have hp : p 0 0 := by simpa [p] using h0
  obtain ⟨x,hx⟩ := branch p hp (fun x n h' => (he x n h').2) (by
    intro x z n hz
    unfold p
    rw [mem_cylinder_iff_eq.mp hz]
    exact id)
  exact range_of_closure hf fun n => (he x n (hx n)).1

/-- An analytic set is measurable in the completion for every s-finite measure. -/
theorem analytic {s : Set α} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl|⟨f,hf,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  exact range_measurable hf

end LevyIntegration.Projection
