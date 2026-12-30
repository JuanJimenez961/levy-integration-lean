module

public import LevyIntegration.Ito.CovariationMatrix

@[expose] public section

/-! # Step approximation of càdlàg weights

Right-continuous steps on [a,b) give left-limit steps on (a,b].
The two approximations have the same uniform error bound.
-/

open MeasureTheory Set Filter Function Metric
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {T : ℝ}

/-- A finite sum of paired half-open interval indicators with matching endpoint conventions. -/
inductive StepPair (T : ℝ) : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | zero : StepPair T (fun _ => 0) (fun _ => 0)
  | add {v w : ℝ → ℝ} (h : StepPair T v w) {a b : ℝ}
      (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (c : ℝ) :
      StepPair T (fun x => v x + (Ico a b).indicator (fun _ => c) x)
        (fun x => w x + (Ioc a b).indicator (fun _ => c) x)

/-- Simultaneously approximate the right-continuous path and its left limits. -/
theorem approx_steps {u : ℝ → ℝ} (hT : 0 < T) (hu : IsCadlag u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v w, StepPair T v w ∧ (∀ s ∈ Ico 0 T, ‖u s - v s‖ ≤ ε) ∧
      (∀ s ∈ Ioc 0 T, ‖leftLim u s - w s‖ ≤ ε) := by
  let R := {b ∈ Icc 0 T | ∃ v w, StepPair T v w ∧
      (∀ s ∈ Ico 0 b, ‖u s - v s‖ ≤ ε) ∧ (∀ s, b ≤ s → v s = 0) ∧
      (∀ s ∈ Ioc 0 b, ‖leftLim u s - w s‖ ≤ ε) ∧ (∀ s, b < s → w s = 0)}
  have hz : 0 ∈ R := by
    refine ⟨⟨le_rfl,hT.le⟩,_,_,StepPair.zero,?_,by simp,?_,by simp⟩ <;> simp
  have extend (a b c : ℝ) (ha : a ∈ R) (hab : a ≤ b) (hb : b ≤ T)
      (he : ∀ t ∈ Ico a b, ‖u t - c‖ ≤ ε) : b ∈ R := by
    obtain ⟨⟨ha,_⟩,v,w,h,hv,hv',hw,hw'⟩ := ha
    refine ⟨⟨ha.trans hab,hb⟩,_,_,h.add ha hab hb c,?_,?_,?_,?_⟩
    · intro s hs
      by_cases ht : a ≤ s
      · rw [indicator_of_mem (show s ∈ Ico a b from ⟨ht,hs.2⟩),hv' s ht,zero_add]
        exact he s ⟨ht,hs.2⟩
      · rw [indicator_of_notMem (fun h' : s ∈ Ico a b => ht h'.1),add_zero]
        exact hv s ⟨hs.1,lt_of_not_ge ht⟩
    · intro s hs
      rw [indicator_of_notMem (fun h' : s ∈ Ico a b => not_lt.mpr hs h'.2), add_zero]
      exact hv' s (hab.trans hs)
    · intro s hs
      by_cases ht : a < s
      · rw [indicator_of_mem (show s ∈ Ioc a b from ⟨ht,hs.2⟩),hw' s ht,zero_add]
        apply le_of_tendsto ((hu.tendsto_nhdsLT_leftLim s).sub_const c).norm
        filter_upwards [Ioo_mem_nhdsLT ht] with t hmem
        exact he t ⟨hmem.1.le,hmem.2.trans_le hs.2⟩
      · rw [indicator_of_notMem (fun h' : s ∈ Ioc a b => ht h'.1),add_zero]
        exact hw s ⟨hs.1,le_of_not_gt ht⟩
    · intro s hs
      rw [indicator_of_notMem (fun h' : s ∈ Ioc a b => not_le.mpr hs h'.2), add_zero]
      exact hw' s (hab.trans_lt hs)
  let r := sSup R
  have hn : R.Nonempty := ⟨0,hz⟩
  have hB : BddAbove R := ⟨T,fun _ ht => ht.1.2⟩
  have hr : r ≤ T := csSup_le hn fun _ ht => ht.1.2
  have hmem : r ∈ R := by
    obtain ⟨δ,hδ,hd⟩ := tendsto_nhdsWithin_nhds.mp (hu.tendsto_nhdsLT_leftLim r) ε hε
    obtain ⟨a,ha,hδ'⟩ := exists_lt_of_lt_csSup hn (show r-δ < r from sub_lt_self _ hδ)
    refine extend a r (leftLim u r) ha (le_csSup hB ha) hr (fun t ht => ?_)
    rw [← dist_eq_norm]
    apply (hd ht.2 ?_).le
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1]
  have heq : r = T := by
    by_contra he
    have hlt := hr.lt_of_ne he
    obtain ⟨δ,hδ,hd⟩ := tendsto_nhdsWithin_nhds.mp
      (continuousWithinAt_Ioi_iff_Ici.mp (hu.isRightContinuous r)).tendsto ε hε
    have hrr : r < min (r+δ) T := lt_min (lt_add_of_pos_right _ hδ) hlt
    refine (not_le.mpr hrr) (le_csSup hB (extend _ _ (u r) hmem hrr.le
      (min_le_right _ _) (fun t ht => ?_)))
    rw [← dist_eq_norm]
    apply (hd ht.1 ?_).le
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [(lt_min_iff.mp ht.2).1]
  rw [heq] at hmem
  obtain ⟨_,v,w,h,hv,_,hw,_⟩ := hmem
  exact ⟨v,w,h,hv,hw⟩

end LevyIntegration.Ito
