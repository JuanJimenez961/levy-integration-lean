module

public import LevyIntegration.Quadratic.Approximation
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # From convergence at fixed times to convergence at moving grid nodes -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

def clampSum (T : ℝ) (X : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  qsum T (fun s => X (min s t)) n (n+1)

private theorem qsum_before (hT : 0 < T) {t : ℝ} (X : ℝ → ℝ) {n r : ℕ}
    (h : itoNode T n r ≤ t) :
    qsum T (fun s => X (min s t)) n r = qsum T X n r := by
  apply Finset.sum_congr rfl
  intro i hi
  have hl := (itoNode_mono hT n).monotone (Finset.mem_range.mp hi : i+1 ≤ r)
  simp only [delta,min_eq_left (hl.trans h),
    min_eq_left (((itoNode_mono hT n) i.lt_succ_self).le.trans (hl.trans h))]

theorem qsum_le_clampSum (hT : 0 < T) {t : ℝ} (X : ℝ → ℝ) {n r : ℕ}
    (hr : r ≤ n+1) (h : itoNode T n r ≤ t) :
    qsum T X n r ≤ clampSum T X t n := by
  rw [← qsum_before hT X h]
  exact qsum_mono _ _ _ hr

private theorem clampSum_after (hT : 0 < T) {t : ℝ} (X : ℝ → ℝ) {n r : ℕ}
    (hr : r ≤ n+1) (h : t ≤ itoNode T n r) :
    clampSum T X t n = qsum T (fun s => X (min s t)) n r := by
  unfold clampSum qsum
  rw [← Finset.sum_range_add_sum_Ico _ hr]
  suffices (∑ i ∈ Finset.Ico r (n+1), delta T (fun s => X (min s t)) n i ^ 2) = 0 by
    rw [this,add_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hl := h.trans ((itoNode_mono hT n).monotone (Finset.mem_Ico.mp hi).1)
  simp [delta,min_eq_right hl,min_eq_right (hl.trans ((itoNode_mono hT n) i.lt_succ_self).le)]

private theorem clampSum_le_qsum (hT : 0 < T) {X : ℝ → ℝ} (hx : ContinuousOn X (Icc 0 T))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, r ≤ n+1 → ∀ t ∈ Icc 0 (itoNode T n r),
      clampSum T X t n ≤ qsum T X n r + ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) _ (Real.sqrt_pos.mpr hε)
  filter_upwards [(itoMesh_tendsto T).eventually_lt_const hδ] with n hn
  rintro r hr t ⟨ht,hl⟩
  rcases ht.eq_or_lt with he|hp
  · subst t
    rw [clampSum_after hT X (Nat.zero_le _) (by simp)]
    simp only [qsum,Finset.range_zero,Finset.sum_empty]
    exact add_nonneg (qsum_nonneg _ _ _ _) hε.le
  have ht' : t ∈ Ioc 0 T := ⟨hp,hl.trans (itoNode_mem hT hr).2⟩
  obtain ⟨i,hi,ha,hb⟩ := grid_cell ht' n
  have hi' := Finset.mem_range.mp hi
  have hir := (itoNode_mono hT n).lt_iff_lt.mp (ha.trans_le hl)
  have hd' : dist t (itoNode T n i) < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ha)]
    rw [itoNode_succ] at hb
    linarith
  have hm := hd t ⟨ht,ht'.2⟩ _ (itoNode_mem hT hi'.le) hd'
  rw [Real.dist_eq] at hm
  have he : (X t - X (itoNode T n i)) ^ 2 ≤ ε := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hm.le 2).trans_eq (Real.sq_sqrt hε.le)
  rw [clampSum_after hT X hi' hb, qsum,Finset.sum_range_succ]
  change qsum T (fun s => X (min s t)) n i + _ ≤ _
  rw [qsum_before hT X ha.le]
  exact add_le_add (qsum_mono _ _ _ hir.le)
    (by simpa only [delta,min_eq_right hb,min_eq_left ha.le] using he)

private theorem coarse_bounds (hT : 0 < T) {A : ℝ → ℝ} (ha : ContinuousOn A (Icc 0 T))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t ∈ Icc 0 T, ∃ i j : ℕ, i ≤ m+1 ∧ j ≤ m+1 ∧
      itoNode T m i ≤ t ∧ t ≤ itoNode T m j ∧
      |A (itoNode T m i) - A t| < ε ∧ |A (itoNode T m j) - A t| < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ha) ε hε
  filter_upwards [(itoMesh_tendsto T).eventually_lt_const hδ] with m hm
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    exact ⟨0,0,by simp [hε]⟩
  obtain ⟨i,hi,hl,hr⟩ := grid_cell (show t ∈ Ioc 0 T from ⟨hp,ht.2⟩) m
  have hi' := Finset.mem_range.mp hi
  refine ⟨i,i+1,hi'.le,hi',hl.le,hr,?_,?_⟩
  · rw [← Real.dist_eq]
    apply hd _ (itoNode_mem hT hi'.le) _ ht
    rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]
    rw [itoNode_succ] at hr
    linarith
  · rw [← Real.dist_eq]
    apply hd _ (itoNode_mem hT hi') _ ht
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr),itoNode_succ]
    linarith

theorem prefixError_of_clampSum (hT : 0 < T) {X A : ℝ → ℝ}
    (hx : ContinuousOn X (Icc 0 T)) (ha : ContinuousOn A (Icc 0 T))
    {k : ℕ → ℕ} (hk : StrictMono k)
    (h : Tendsto (fun j =>
      NNReal.toReal ((Finset.range (j+2)).sup fun i =>
        ‖clampSum T X (itoNode T j i) (k j) - A (itoNode T j i)‖₊)) atTop (𝓝 0)) :
    Tendsto (fun j => prefixError T X A (k j)) atTop (𝓝 0) := by
  refine prefixError_iff.mpr fun r hr => Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < ε/4 := by positivity
  filter_upwards [h.eventually_lt_const hp,
    hk.tendsto_atTop.eventually (clampSum_le_qsum hT hx hp),coarse_bounds hT ha hp]
    with j hj hc hd
  have hb (i) (hi : i ≤ j+1) :
      |clampSum T X (itoNode T j i) (k j) - A (itoNode T j i)| < ε/4 := by
    refine lt_of_le_of_lt ?_ hj
    rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i =>
      ‖clampSum T X (itoNode T j i) (k j) - A (itoNode T j i)‖₊)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  obtain ⟨a,b,hai,hbi,hl,hu,h1,h2⟩ := hd _ (itoNode_mem hT (hr j))
  have hlo := hc _ (hr j) _ ⟨(itoNode_mem hT hai).1,hl⟩
  have hhi := qsum_le_clampSum hT X (hr j) hu
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · linarith only [he,hlo,(abs_lt.mp (hb a hai)).1,(abs_lt.mp h1).1]
  · linarith only [he,hhi,(abs_lt.mp (hb b hbi)).2,(abs_lt.mp h2).2]

end LevyIntegration.Ito
