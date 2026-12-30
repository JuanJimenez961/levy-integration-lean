module

public import LevyIntegration.StochasticExponential.Series
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Uniqueness of the signed linear jump equation

At a first possible disagreement the left limits still agree. On a
sufficiently short interval to the right, the remaining variation is
strictly less than one. This also covers an accumulation of jump times.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

private theorem small_tail (hg : LocalSum g) (ht : 0 ≤ t) :
    ∃ T > t, Summable ((Ioc t T).indicator (fun s => ‖g s‖)) ∧
      (∑' s, (Ioc t T).indicator (fun s => ‖g s‖) s) < 1 := by
  have h : Tendsto (fun u => ∑' s, (Ioc t u).indicator (fun s => ‖g s‖) s)
      (𝓝[>] t) (𝓝 (∑' _ : ℝ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (hg.norm (t+1)) ?_ ?_
    · intro s
      apply tendsto_const_nhds.congr'
      by_cases hs : t < s
      · filter_upwards [Ico_mem_nhdsGT hs] with u hu
        simp [indicator,mem_Ioc,not_le.mpr hu.2]
      exact Eventually.of_forall fun u => by simp [indicator,mem_Ioc,hs]
    filter_upwards [Icc_mem_nhdsGT (lt_add_one t)] with u hu
    intro s
    by_cases hs : s ∈ Ioc t u
    · rw [indicator_of_mem hs,indicator_of_mem (Ioc_subset_Ioc ht hu.2 hs),norm_norm]
    rw [indicator_of_notMem hs,norm_zero]
    exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  rw [tsum_zero] at h
  obtain ⟨T,h₁,h₂⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and
    self_mem_nhdsWithin).exists
  have h' := (hg.norm T).indicator (Ioc t T)
  rw [indicator_indicator,inter_eq_left.mpr (Ioc_subset_Ioc ht le_rfl)] at h'
  exact ⟨T,h₂,h',h₁⟩

private theorem vanish (hg : LocalSum g) (hx : IsCadlag X)
    (h : ∀ t, 0 ≤ t → HasSum (fun s : Ioc 0 t => leftLim X s * g s) (X t)) :
    ∀ t, 0 ≤ t → X t = 0 := by
  by_contra! hn
  let S := {t | 0 ≤ t ∧ X t ≠ 0}
  have hs : S.Nonempty := hn
  have hlo : 0 ∈ lowerBounds S := fun s h => h.1
  let t := sInf S
  have ht : 0 ≤ t := le_csInf hs hlo
  have hz (s : ℝ) (hs : 0 < s) (hst : s ≤ t) : leftLim X s = 0 := by
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [Ico_mem_nhdsLT hs] with u hu
    symm
    by_contra h'
    exact (hu.2.trans_le hst).not_ge (csInf_le ⟨0,hlo⟩ (show u ∈ S from ⟨hu.1,h'⟩))
  obtain ⟨T,hT,hg',hb⟩ := small_tail hg ht
  let A := (fun s => ‖X s‖) '' Icc 0 T
  let B := sSup A
  have hn : A.Nonempty := ⟨_,0,⟨le_rfl,ht.trans hT.le⟩,rfl⟩
  have hA : BddAbove A := by
    obtain ⟨K,hK⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
      (isCompact_Icc (a := 0) (b := T))).exists_norm_le
    exact ⟨K,by rintro _ ⟨s,hs,rfl⟩; exact hK _ ⟨s,hs,rfl⟩⟩
  have hB (s : ℝ) (hs : s ∈ Icc 0 T) : ‖X s‖ ≤ B := le_csSup hA ⟨s,hs,rfl⟩
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hs (show sInf S < T from hT)
  have hp : 0 < B := (norm_pos_iff.mpr hu.2).trans_le (hB u ⟨hu.1,hu'.le⟩)
  refine (mul_lt_of_lt_one_right hp hb).not_ge (csSup_le hn ?_)
  rintro _ ⟨r,hr,rfl⟩
  have hh := (hasSum_subtype_iff_indicator (f := fun s => leftLim X s * g s)).mp (h r hr.1)
  change ‖X r‖ ≤ _
  rw [← hh.tsum_eq,← tsum_mul_left]
  refine le_trans (norm_tsum_le_tsum_norm hh.summable.norm)
    (Summable.tsum_le_tsum ?_ hh.summable.norm (hg'.mul_left B))
  intro s
  have hnn : 0 ≤ B * (Ioc t T).indicator (fun s => ‖g s‖) s :=
    mul_nonneg hp.le (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  by_cases hm : s ∈ Ioc 0 r
  · rw [indicator_of_mem hm,norm_mul]
    by_cases hst : s ≤ t
    · rw [hz s hm.1 hst,norm_zero,zero_mul]
      exact hnn
    rw [indicator_of_mem (show s ∈ Ioc t T from ⟨lt_of_not_ge hst,hm.2.trans hr.2⟩)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_of_tendsto (hx.tendsto_nhdsLT_leftLim s).norm
    filter_upwards [Ico_mem_nhdsLT hm.1] with v hv
    exact hB v ⟨hv.1,hv.2.le.trans (hm.2.trans hr.2)⟩
  rw [indicator_of_notMem hm,norm_zero]
  exact hnn

theorem LocalSum.unique (hg : LocalSum g) (hx : IsCadlag X)
    (h : ∀ t, 0 ≤ t → HasSum (fun s : Ioc 0 t => leftLim X s * g s) (X t - 1)) :
    ∀ t, 0 ≤ t → X t = product g t := by
  have hv := vanish hg (hx.sub hg.cadlag) (by
    intro t ht
    have hh := (h t ht).sub (hg.equation t)
    rw [sub_sub_sub_cancel_right] at hh
    refine (show (fun s : Ioc 0 t => leftLim (X - product g) s * g s) = _ from ?_) ▸ hh
    funext s
    change leftLim (fun x => X x - product g x) s * _ = _
    rw [leftLim_eq_of_tendsto ((hx.tendsto_nhdsLT_leftLim s).sub
      (hg.cadlag.tendsto_nhdsLT_leftLim s)),sub_mul])
  exact fun t ht => sub_eq_zero.mp (hv t ht)

end LevyIntegration.Exponential
