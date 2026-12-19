module

public import LevyIntegration.CellSums
public import LevyIntegration.CellSimple
public import LevyIntegration.Extension
public import LevyIntegration.OnePoint

@[expose] public section

/-!
# The energy of the retained jumps

A simple field has finitely many values. At any fixed cutoff all marks
that can contribute lie in a set of finite measure. If each cell contains
at most one such point, its integral recovers the retained jump there.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω}

private theorem possible_marks (hH : ξ.SimpleField H) (j : ℕ) :
    ∃ B : Set ℝ, MeasurableSet B ∧ ξ.ν B ≠ ∞ ∧
      ∀ x : ST d × Ω, ∀ z ∉ B, above j (H x * z) = 0 := by
  let _ := hH.2.1.fintype
  let S := fun r : range H => {z : ℝ | 1 / ((j:ℝ)+1) < |(r:ℝ) * z|}
  have hm (r : range H) : MeasurableSet (S r) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_const.mul measurable_id))
  refine ⟨⋃ r, S r, MeasurableSet.iUnion hm, ?_, ?_⟩
  · refine ne_top_of_le_ne_top ?_ (measure_iUnion_fintype_le ξ.ν S)
    refine ENNReal.sum_ne_top.mpr fun r _ => ?_
    let c := ((j:ℝ≥0∞)+1)^(2:ℝ)
    have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (ξ.scaled_two_finite r)) ?_
    unfold scaledMoment
    rw [← lintegral_indicator_one (hm r), ← lintegral_const_mul' _ _ hc]
    exact lintegral_mono fun z => above_count_bound j ((r:ℝ)*z)
  · intro x z hz
    exact ite_eq_right (fun h => hz (mem_iUnion.mpr ⟨⟨H x, mem_range_self x⟩, h⟩))

/-- On the event of no collisions in the selected marks, the sum over
cells of capped squares is exactly the sample integral of capped squares. -/
theorem SimpleField.retained_cells (hH : ξ.SimpleField H) {D : Set (ST d)}
    (hs : ∀ z : ST d × Ω, z.1 ∉ D → H z = 0) (j : ℕ) :
    ∃ B : Set ℝ, MeasurableSet B ∧ ξ.ν B ≠ ∞ ∧ ∀ {n : ℕ} (C : CellPartition D n),
      ∀ᵐ ω ∂P, (¬ ∃ i, 1 < ξ.N ω (C.cell i ×ˢ B)) →
      (∫⁻ a, min 1 (‖retain (jump H) j ω a‖ₑ ^ (2:ℕ)) ∂ξ.N ω) =
        ∑ i, min 1 (‖∫ a, retain (jump ((Prod.fst ⁻¹' C.cell i).indicator H)) j ω a
          ∂ξ.N ω‖ₑ ^ (2:ℕ)) := by
  obtain ⟨B,hB,hf,hz⟩ := possible_marks hH j
  refine ⟨B,hB,hf,?_⟩
  intro n C
  filter_upwards [ξ.ae_null_of_lt_one] with ω hω
  intro h
  let F := fun i => retain (jump ((Prod.fst ⁻¹' C.cell i).indicator H)) j ω
  have hm (i) : Measurable (F i) := ((hH.cell (C.meas i)).1.jump.truncate j).path ω
  have hout (i) (a : Mark d) (ha : a.1 ∉ C.cell i) : F i a = 0 := by
    have hx : (a.1,ω) ∉ Prod.fst ⁻¹' C.cell i := ha
    simp [F, retain, jump, indicator_of_notMem hx, above]
  have hin (i) (a : Mark d) (ha : a.1 ∈ C.cell i) :
      F i a = above j (H (a.1,ω) * a.2) := by
    have hx : (a.1,ω) ∈ Prod.fst ⁻¹' C.cell i := ha
    simp only [F, retain, jump, indicator_of_mem hx]
  have hcell (i) : (∫⁻ a, min 1 (‖F i a‖ₑ ^ (2:ℕ)) ∂ξ.N ω) =
      min 1 (‖∫ a, F i a ∂ξ.N ω‖ₑ ^ (2:ℕ)) := by
    refine one_point_sq hω ((C.meas i).prod hB)
      (le_of_not_gt fun hc => h ⟨i,hc⟩) (hm i) ?_
    intro a ha
    by_cases he : a.1 ∈ C.cell i
    · rw [hin i a he]
      exact hz _ _ (fun hb => ha ⟨he,hb⟩)
    · exact hout _ _ he
  let U := fun i a => min 1 (‖F i a‖ₑ ^ (2:ℕ))
  calc
    _ = ∫⁻ a, ∑ i, U i a ∂ξ.N ω := by
      apply lintegral_congr
      intro a
      by_cases hd : a.1 ∈ D
      · obtain ⟨i,hi⟩ := C.cover a.1 hd
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun k _ hk => by
          have he : a.1 ∉ C.cell k := disjoint_left.mp (C.disj (Ne.symm hk)) hi
          simp [U, hout k a he])]
        simp only [U, hin i a hi, retain, jump]
      · have he (i) := hout i a (fun ha => hd (C.sub i ha))
        simp [U, he, retain, jump, hs (a.1,ω) hd, above]
    _ = ∑ i, ∫⁻ a, U i a ∂ξ.N ω := lintegral_finsetSum _
      (fun i _ => measurable_const.min ((hm i).eNorm.pow_const (2:ℕ)))
    _ = _ := Finset.sum_congr rfl fun i _ => hcell i

end LevyIntegration.Noise
