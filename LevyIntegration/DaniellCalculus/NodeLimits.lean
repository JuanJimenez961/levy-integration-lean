module

public import LevyIntegration.Quadratic.Approximation
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # What the unweighted prefix limit determines pathwise -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {x a : ℝ → ℝ} {s t : ℝ} {k : ℕ → ℕ}

structure PrefixLimit (T : ℝ) (x a : ℝ → ℝ) (k : ℕ → ℕ) : Prop where
  positive : 0 < T
  path : IsCadlag x
  clock : IsCadlag a
  subsequence : StrictMono k
  limit : Tendsto (fun j => prefixError T x a (k j)) atTop (𝓝 0)

namespace PrefixLimit

theorem moving (h : PrefixLimit T x a k) {i : ℕ → ℕ}
    (hi : ∀ n, i n ≤ n+1) {c : ℝ}
    (hc : Tendsto (fun n => a (itoNode T n (i n))) atTop (𝓝 c)) :
    Tendsto (fun j => qsum T x (k j) (i (k j))) atTop (𝓝 c) := by
  have hl := prefixError_iff.mp h.limit (i ∘ k) (fun j => hi (k j))
  simpa only [comp_apply,sub_add_cancel,zero_add] using hl.add (hc.comp h.subsequence.tendsto_atTop)

private theorem upper_nodes (hs : s ∈ Icc 0 T) :
    ∃ i : ℕ → ℕ, (∀ n, i n ≤ n+1) ∧ Tendsto (fun n => itoNode T n (i n)) atTop (𝓝[≥] s) := by
  rcases hs.1.eq_or_lt with rfl|hp
  · refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_⟩
    simp only [itoNode_zero]
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => le_rfl⟩
  choose i hi hz using grid_cell (show s ∈ Ioc 0 T from ⟨hp,hs.2⟩)
  exact ⟨fun n => i n+1,fun n => Finset.mem_range.mp (hi n),(grid_enclosing_tendsto hz).2⟩

theorem monotone (h : PrefixLimit T x a k) : MonotoneOn a (Icc 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨i,hi,hu⟩ := upper_nodes hs
  obtain ⟨j,hj,hv⟩ := upper_nodes ht
  have hr r := (continuousWithinAt_Ioi_iff_Ici.mp (h.clock.isRightContinuous r)).tendsto
  refine le_of_tendsto_of_tendsto (h.moving hi ((hr s).comp hu)) (h.moving hj ((hr t).comp hv)) ?_
  have he := (hu.mono_right nhdsWithin_le_nhds).eventually_lt
    (hv.mono_right nhdsWithin_le_nhds) hlt
  filter_upwards [h.subsequence.tendsto_atTop.eventually he] with n hn
  exact qsum_mono T x _ ((itoNode_mono h.positive _).lt_iff_lt.mp hn).le

theorem jump (h : PrefixLimit T x a k) (hs : s ∈ Ioc 0 T) :
    a s - leftLim a s = (x s - leftLim x s)^2 := by
  choose i hi hz using grid_cell hs
  obtain ⟨hl,hr⟩ := grid_enclosing_tendsto hz
  have hu := h.moving (i := fun n => i n+1) (fun n => Finset.mem_range.mp (hi n))
    ((continuousWithinAt_Ioi_iff_Ici.mp (h.clock.isRightContinuous s)).tendsto.comp hr)
  have hv := h.moving (i := i) (fun n => (Finset.mem_range.mp (hi n)).le)
    ((h.clock.tendsto_nhdsLT_leftLim s).comp hl)
  have hf : Tendsto (fun n => delta T x n (i n)) atTop (𝓝 (x s-leftLim x s)) :=
    ((continuousWithinAt_Ioi_iff_Ici.mp (h.path.isRightContinuous s)).tendsto.comp hr).sub
      ((h.path.tendsto_nhdsLT_leftLim s).comp hl)
  refine tendsto_nhds_unique (hu.sub hv) (((hf.comp h.subsequence.tendsto_atTop).pow 2).congr ?_)
  intro n
  simp only [comp_apply,qsum,Finset.sum_range_succ,add_sub_cancel_left]

end PrefixLimit
end LevyIntegration.Ito
