module

public import LevyIntegration.Process.MarkedMartingale

@[expose] public section

/-! # Predictable representatives of left limits

A dense deterministic grid approaches each positive time strictly from
below. The liminf defines a predictable function even on exceptional paths.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal Topology
noncomputable section
namespace LevyIntegration

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {ξ : Noise d P} {M : ℝ≥0 → Ω → ℝ}

def pastGrid (t : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => let r := denseSeq ℝ≥0 n
           if r < t ∧ pastGrid t n < r then r else pastGrid t n

private theorem pastGrid_tendsto {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (pastGrid t) atTop (𝓝[<] t) := by
  have hm : Monotone (pastGrid t) := monotone_nat_of_le_succ fun n => by
    rw [pastGrid]
    split
    · next h => exact h.2.le
    · exact le_rfl
  have hl (n : ℕ) : pastGrid t n < t := by
    induction n with
    | zero => exact ht
    | succ n ih =>
      rw [pastGrid]
      split
      · next h => exact h.1
      · exact ih
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, fun b hb =>
    Eventually.of_forall fun n => (hl n).trans hb⟩, Eventually.of_forall hl⟩
  intro b hb
  obtain ⟨_,⟨i,rfl⟩,hi,hi'⟩ := (denseRange_denseSeq ℝ≥0).exists_between hb
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  apply lt_of_lt_of_le _ (hm hn)
  rw [pastGrid]
  split
  · exact hi
  · next h => exact hi.trans_le (le_of_not_gt fun h' => h ⟨hi',h'⟩)

/-- Predictable left limit with value zero at the origin. -/
def leftEval (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  liminf (fun n => if 0 < t then M (pastGrid t n) ω else 0) atTop

omit m in
theorem leftEval_eq_of_tendsto {ω : Ω} {t : ℝ≥0} (ht : 0 < t) {x : ℝ}
    (hx : Tendsto (fun s => M s ω) (𝓝[<] t) (𝓝 x)) : leftEval M t ω = x := by
  simp only [leftEval, ite_eq_left ht]
  exact (hx.comp (pastGrid_tendsto ht)).liminf_eq

omit m in
theorem leftEval_eq_leftLim {ω : Ω} (hc : IsCadlag (fun s => M s ω))
    {t : ℝ≥0} (ht : 0 < t) : leftEval M t ω = Function.leftLim (fun s => M s ω) t :=
  leftEval_eq_of_tendsto ht (hc.tendsto_nhdsLT_leftLim t)

namespace Noise

theorem leftEval_predictable (ha : Adapted ξ.F M) :
    Measurable[ξ.F.predictable] (Function.uncurry (leftEval M)) := by
  have step (s : ℝ≥0) : Measurable[ξ.F.predictable]
      (fun z : ℝ≥0 × Ω => if s < z.1 then M s z.2 else 0) := by
    intro B hB
    let A := Ioi s ×ˢ (M s ⁻¹' B)
    have hA : MeasurableSet[ξ.F.predictable] A :=
      measurableSet_predictable_Ioi_prod (ha s hB)
    by_cases hb : 0 ∈ B
    · have he : (fun z : ℝ≥0 × Ω => if s < z.1 then M s z.2 else 0) ⁻¹' B =
          A ∪ (Ioi s ×ˢ (univ : Set Ω))ᶜ := by
        ext z
        by_cases h : s < z.1 <;> simp [A,h,hb]
      rw [he]
      exact hA.union (measurableSet_predictable_Ioi_prod (𝓕 := ξ.F) MeasurableSet.univ).compl
    · have he : (fun z : ℝ≥0 × Ω => if s < z.1 then M s z.2 else 0) ⁻¹' B = A := by
        ext z
        by_cases h : s < z.1 <;> simp [A,h,hb]
      rw [he]
      exact hA
  let G := fun n (z : ℝ≥0 × Ω) => if 0 < z.1 then M (pastGrid z.1 n) z.2 else 0
  have hm (n : ℕ) : Measurable (fun t => pastGrid t n) ∧
      Measurable[ξ.F.predictable] (G n) := by
    induction n with
    | zero => exact ⟨measurable_const,step 0⟩
    | succ n ih =>
      let r := denseSeq ℝ≥0 n
      have hp : MeasurableSet {t : ℝ≥0 | r < t ∧ pastGrid t n < r} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_lt ih.1 measurable_const)
      have he : G (n+1) = fun z => if r < z.1 ∧ pastGrid z.1 n < r then
          (if r < z.1 then M r z.2 else 0) else G n z := by
        funext z
        simp only [G,pastGrid,r]
        split_ifs <;> first | rfl | grind [show 0 ≤ denseSeq ℝ≥0 n from bot_le]
      rw [he]
      exact ⟨Measurable.ite hp measurable_const ih.1,
        Measurable.ite (hp.preimage ξ.predictable_time) (step r) ih.2⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  exact Measurable.liminf (fun n => (hm n).2)

theorem leftEval_measurable (ha : Adapted ξ.F M) :
    Measurable (Function.uncurry (leftEval M)) := by
  apply (leftEval_predictable ha).mono _ le_rfl
  exact measurableSpace_le_predictable_of_measurableSet
    (fun _ h => (measurableSet_singleton _).prod (ξ.F.le _ _ h))
    (fun _ _ h => measurableSet_Ioi.prod (ξ.F.le _ _ h))

/-- The left-limit process lifted to all marks. -/
def leftMark (d : ℕ) (M : ℝ≥0 → Ω → ℝ) : MarkField d Ω :=
  fun ω a => leftEval M (markTime a).toNNReal ω

theorem leftMark_predictable (ha : Adapted ξ.F M) : ξ.RealPredictable (leftMark d M) := by
  constructor
  · have ht : Measurable (fun z : Ω × Mark d => ((markTime z.2).toNNReal,z.1)) :=
      (((show Measurable (fun x : ℝ => x.toNNReal) by fun_prop).comp
        (measurable_markTime.comp measurable_snd)).prodMk measurable_fst)
    have hh := (leftEval_measurable (ξ := ξ) (M := M) ha).comp ht
    simp only [Function.comp_def,Function.uncurry] at hh ⊢
    exact hh
  · simp only [leftMark, markTime, Real.toNNReal_coe]
    have ht : @Measurable (((ℝ≥0 × Ω) × Space d) × ℝ) (ℝ≥0 × Ω)
        ((ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)) ξ.F.predictable
        (fun z => z.1.1) := measurable_fst.fst
    have hh := (leftEval_predictable (ξ := ξ) (M := M) ha).comp ht
    simp only [Function.comp_def, Function.uncurry] at hh
    exact hh

end Noise
end LevyIntegration
