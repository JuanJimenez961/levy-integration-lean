module

public import LevyIntegration.DaniellCalculus.Ito

@[expose] public section

/-! # First exit from a bounded interval along a right-continuous process -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

open TopologicalSpace

/-- First exit from the closed interval of radius 1/n. At n = 0 this
is identically infinity. Dense times ensure measurability even for
right continuity only outside an exceptional set. -/
def firstExit (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ k : ℕ, ⨅ (_ : 1 < (n:ℝ) * |X (denseSeq ℝ≥0 k) ω|), ↑(denseSeq ℝ≥0 k)

variable {ω : Ω} {s t : ℝ≥0} {n : ℕ}

omit m in
theorem firstExit_lt :
    firstExit X n ω < ↑t ↔ ∃ k, denseSeq ℝ≥0 k < t ∧ 1 < (n:ℝ) * |X (denseSeq ℝ≥0 k) ω| := by
  simp only [firstExit,iInf_lt_iff,WithTop.coe_lt_coe,exists_prop,and_comm]

theorem firstExit_stopping (ha : Adapted ξ.F X) (n : ℕ) : IsStoppingTime ξ.F (firstExit X n) := by
  let _ := ξ.rightContinuous
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp_rw [firstExit_lt,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases h : denseSeq ℝ≥0 k < t
  · simp only [h,true_and]
    exact ξ.F.mono h.le _ (measurableSet_lt measurable_const
      (measurable_const.mul (continuous_abs.measurable.comp (ha _))))
  simp [h]

omit m in
theorem firstExit_lt_of_gt (hr : IsRightContinuous (fun u => X u ω))
    (hs : s < t) (hx : 1 < (n:ℝ) * |X s ω|) : firstExit X n ω < ↑t := by
  have he : {u : ℝ≥0 | 1 < (n:ℝ) * |X u ω|} ∈ 𝓝[>] s :=
    ((hr s).abs.const_mul (n:ℝ)) (lt_mem_nhds hx)
  obtain ⟨v,hv,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min hs hv)
  exact firstExit_lt.mpr ⟨i,(lt_min_iff.mp hj).1,hh ⟨hi,(lt_min_iff.mp hj).2⟩⟩

omit m in
theorem firstExit_lower (hr : IsRightContinuous (fun u => X u ω))
    (hs : firstExit X n ω = ↑s) : 1 ≤ (n:ℝ) * |X s ω| := by
  by_contra! h
  have he : {u : ℝ≥0 | (n:ℝ) * |X u ω| < 1} ∈ 𝓝[>] s :=
    ((hr s).abs.const_mul (n:ℝ)) (gt_mem_nhds h)
  obtain ⟨v,hv,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨k,hk,hk'⟩ := firstExit_lt.mp (hs.trans_lt (WithTop.coe_lt_coe.mpr hv))
  have hk₀ : s ≤ denseSeq ℝ≥0 k := le_of_not_gt fun hlt =>
    (firstExit_lt.mpr ⟨k,hlt,hk'⟩).ne hs
  rcases hk₀.eq_or_lt with h₁|h₁
  · exact hk'.not_ge ((h₁ ▸ h : (n:ℝ) * |X (denseSeq ℝ≥0 k) ω| < 1).le)
  exact hk'.not_ge (le_of_lt (hh ⟨h₁,hk⟩))

omit m in
theorem firstExit_upper (hc : IsCadlag (fun u => X u ω)) (hs : 0 < s)
    (ht : (s : WithTop ℝ≥0) ≤ firstExit X n ω) :
    (n:ℝ) * |leftEval X s ω| ≤ 1 := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  rw [leftEval_eq_leftLim hc hs]
  apply le_of_tendsto ((hc.tendsto_nhdsLT_leftLim s).abs.const_mul (n:ℝ))
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact le_of_not_gt fun h => ht.not_gt (firstExit_lt_of_gt hc.isRightContinuous hu h)

omit m in
theorem eventually_firstExit_lt (hr : IsRightContinuous (fun u => X u ω))
    (hst : s < t) (hx : X s ω ≠ 0) :
    ∀ᶠ n in atTop, firstExit X n ω < ↑t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / |X s ω|)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact firstExit_lt_of_gt hr hst ((div_lt_iff₀ (abs_pos.mpr hx)).mp
    (hk.trans_le (Nat.cast_le.mpr hn)))

omit m in
theorem firstExit_vanish (hr : IsRightContinuous (fun u => X u ω)) (hs : 0 < s) :
    ∀ᶠ n in atTop, (s : WithTop ℝ≥0) ≤ firstExit X n ω → leftEval X s ω = 0 := by
  by_cases hu : ∃ u < s, X u ω ≠ 0
  · obtain ⟨u,hu,he⟩ := hu
    filter_upwards [eventually_firstExit_lt hr hu he] with n hn using fun h => (hn.not_ge h).elim
  push Not at hu
  refine Eventually.of_forall fun _ _ => leftEval_eq_of_tendsto hs ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with u h using (hu u h).symm

omit m in
theorem zero_of_stopped_limit (hr : IsRightContinuous (fun u => X u ω))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hl : Tendsto (fun j => (k j:ℝ) * stoppedProcess X (firstExit X (k j)) t ω) atTop (𝓝 0))
    (hst : s < t) : X s ω = 0 := by
  by_contra hz
  have he := hk.eventually (eventually_firstExit_lt hr hst hz)
  have hn := hl.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
  obtain ⟨j,hj,h⟩ := (he.and hn).exists
  have hτ : firstExit X (k j) ω = ↑(capTime t (firstExit X (k j) ω)) := by
    rw [capTime_coe,min_eq_right hj.le]
  simp only [abs_mul,Nat.abs_cast] at h
  exact (firstExit_lower hr hτ).not_gt h

end SimpleRule
end LevyIntegration.Noise
