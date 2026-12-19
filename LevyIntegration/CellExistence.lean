module

public import LevyIntegration.CellSums
import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-! # Partitions with small cells for the space-time measure

Cover a compact part of the window with neighborhoods of small measure.
The part outside the compact set fits in a single additional cell.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration

variable {d : ℕ} {D : Set (ST d)}

private theorem small_cover {ε : ℝ≥0∞} (he : 0 < ε) (hD : MeasurableSet D)
    (hf : base d D ≠ ∞) :
    ∃ n : ℕ, ∃ U : Fin n → Set (ST d),
      (∀ i, MeasurableSet (U i)) ∧ (∀ i, U i ⊆ D) ∧
      (∀ i, base d (U i) ≤ ε) ∧ (∀ y ∈ D, ∃ i, y ∈ U i) := by
  classical
  let _ : IsLocallyFiniteMeasure (base d) := by unfold base; infer_instance
  obtain ⟨K, -, hc, ht⟩ := hD.exists_isCompact_sdiff_lt hf he.ne'
  have hs (y : ST d) : base d {y} < ε := by
    rw [← Set.singleton_prod_singleton (a := y.1) (b := y.2), base, Measure.prod_prod,
      measure_singleton, zero_mul]
    exact he
  choose V hv hvOpen hvSmall using fun y => Set.exists_isOpen_lt_of_lt {y} ε (hs y)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover V hvOpen
    (fun y _ => mem_iUnion.mpr ⟨y,hv y (Set.mem_singleton _)⟩)
  let U : Option ↥s → Set (ST d) := fun i =>
    match i with
    | none => D \ K
    | some a => D ∩ V a
  let e := Fintype.equivFin (Option ↥s)
  refine ⟨_, U ∘ e.symm, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    cases e.symm i with
    | none => exact hD.diff hc.measurableSet
    | some a => exact hD.inter (hvOpen a).measurableSet
  · intro i
    simp only [Function.comp_apply]
    cases e.symm i with
    | none => exact Set.sdiff_subset
    | some a => exact Set.inter_subset_left
  · intro i
    simp only [Function.comp_apply]
    cases e.symm i with
    | none => exact ht.le
    | some a => exact (measure_mono Set.inter_subset_right).trans (hvSmall a).le
  · intro y hy
    by_cases h : y ∈ K
    · obtain ⟨a, ha, hy'⟩ := mem_iUnion₂.mp (hs h)
      refine ⟨e (some ⟨a,ha⟩), ?_⟩
      rw [Function.comp_apply, e.symm_apply_apply]
      exact ⟨hy, hy'⟩
    · refine ⟨e none, ?_⟩
      rw [Function.comp_apply, e.symm_apply_apply]
      exact ⟨hy,h⟩

/-- Every measurable finite window has a finite partition with all cell
measures below a prescribed positive bound. -/
theorem exists_cells (hD : MeasurableSet D) (hf : base d D ≠ ∞) {ε : ℝ≥0∞}
    (he : 0 < ε) : ∃ (n : ℕ) (C : CellPartition D n), ∀ i, base d (C.cell i) ≤ ε := by
  obtain ⟨n,U,hm,hd,hs,hc⟩ := small_cover he hD hf
  refine ⟨n, ⟨disjointed U, ?_, disjoint_disjointed U, ?_, fun i =>
    (disjointed_subset U i).trans (hd i)⟩, fun i =>
    (measure_mono (disjointed_subset U i)).trans (hs i)⟩
  · intro i
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (hm i).diff ((Finset.Iio i).measurableSet_biUnion fun j _ => hm j)
  · intro y hy
    rw [← mem_iUnion, iUnion_disjointed]
    exact mem_iUnion.mpr (hc y hy)

end LevyIntegration
