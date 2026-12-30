module

public import LevyIntegration.DoleansDade.Inverse

@[expose] public section

/-! # Uniqueness of the stochastic exponential for nonnegative marks -/

open MeasureTheory Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}
variable {Y : ℝ≥0 → Ω → ℝ}

theorem SolvesDD.paths (hy : ξ.SolvesDD R Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 1 ∧ IsCadlag (fun t => Y t ω) ∧
      ∀ t : ℝ≥0, 0 < t → Y t ω = Function.leftLim (fun u => Y u ω) t *
        (1 + sliceValue (ξ.N ω) (R ω) t) := by
  obtain ⟨_,_,hc,U,X,hu,hq,hx,_,hc',he⟩ := hy
  choose k _ hp using fun n => (hu n).marked_approximation (hq n) (hx n)
    ((hc' n).mono fun _ h => h.isRightContinuous)
  filter_upwards [hc,he,ae_all_iff.mpr hp] with ω h ha hω
  have hY : IsCadlag (fun t => Y t ω) := by
    simpa only [Function.comp_def,Pi.add_apply,id_eq,sub_add_cancel] using
      h.continuous_comp (continuous_id.add (continuous_const (y := (1:ℝ))))
  refine ⟨?_,hY,?_⟩
  · obtain ⟨n,_,hn⟩ := (ha 0).exists
    exact sub_eq_zero.mp ((hn 0 le_rfl).symm.trans (hω n).1)
  · intro t ht
    obtain ⟨n,hn,hn'⟩ := (ha t).exists
    have hl := dd_left_transfer (hω n).2.1 hn' ht le_rfl
    rw [← leftEval_eq_leftLim hY ht,hl]
    have hj := dd_jump_transfer (hω n).2.1 (hω n).2.2.1 hn' hn ht le_rfl
    rw [hn' t le_rfl] at hj
    linarith

private theorem dense_inverse (hy : ξ.SolvesDD R Y) (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → (∀ u ≤ t, δ ≤ Y u ω) →
      Y t ω = ξ.ddProcess R M t ω := by
  obtain ⟨_,_,_,U,X,hu,hq,hx,ha,hc,he⟩ := hy
  choose k _ hp using fun n => (hu n).marked_approximation (hq n) (hx n)
    ((hc n).mono fun _ h => h.isRightContinuous)
  choose f hf hlog using fun j : ℕ =>
    logTest_exists (show (0:ℝ) < 1/(j+1:ℝ) by positivity)
  choose I hi hit using fun n j => (hu n).ito_C2 (hq n) (hx n) (ha n) (hc n) (hf j)
  filter_upwards [he,ξ.ae_simpleSample,hR.ddClock_integrable hn h2,ae_all_iff.mpr hp,
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hit n),
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => (hi n j).locality hR h2 hM t]
    with ω hw hs hg hω hito hloc
  intro δ hd hb
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).exists
  obtain ⟨n,hn',hn''⟩ := (hw t).exists
  refine dd_inverse_on_interval (hn ω) hs hg (hω n).2.1 (hω n).1 (hω n).2.2.1 hn'' hn'
    (by positivity : (0:ℝ) < 1/(j+1:ℝ)) (fun u hu' => le_trans (le_of_lt hj) (hb u hu'))
    (hlog j) ?_
  intro H
  rw [← hloc n j H]
  exact hito n j t

/-- A first possible disagreement cannot be a jump. Right continuity then
gives a larger interval where the logarithmic inverse remains available. -/
private theorem continue_inverse {X Y : ℝ≥0 → ℝ}
    (hx : IsCadlag X) (hy : IsCadlag Y)
    (hpos : ∀ b : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ u ≤ b, δ ≤ X u)
    (hstart : X 0 = Y 0)
    (hjump : ∀ t, 0 < t → Function.leftLim X t = Function.leftLim Y t → X t = Y t)
    (hinv : ∀ j, ∀ δ : ℝ, 0 < δ → (∀ u ≤ denseSeq ℝ≥0 j, δ ≤ Y u) →
      X (denseSeq ℝ≥0 j) = Y (denseSeq ℝ≥0 j)) : ∀ t, X t = Y t := by
  by_contra! h
  let S := {t | X t ≠ Y t}
  have hs : S.Nonempty := h
  let t := sInf S
  have hbefore (u) (hu : u < t) : X u = Y u := by
    by_contra hh
    exact not_le.mpr hu (csInf_le (OrderBot.bddBelow S) (show u ∈ S from hh))
  have he : X t = Y t := by
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
    · rwa [← ht]
    apply hjump t ht
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    apply tendsto_nhds_unique_of_eventuallyEq (hx.tendsto_nhdsLT_leftLim t)
      (hy.tendsto_nhdsLT_leftLim t)
    filter_upwards [self_mem_nhdsWithin] with u hu using hbefore u hu
  obtain ⟨δ,hd,hb⟩ := hpos t
  have hh : δ/2 < Y t := (half_lt_self hd).trans_le ((hb t le_rfl).trans_eq he)
  obtain ⟨s,hs',hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hy.isRightContinuous t).tendsto.eventually (lt_mem_nhds hh))
  have hlow (u) (hu : u < s) : δ/2 ≤ Y u := by
    rcases lt_trichotomy u t with h|rfl|h
    · exact (half_le_self hd.le).trans ((hb _ h.le).trans_eq (hbefore _ h))
    · exact hh.le
    · exact le_of_lt (hsub (show u ∈ Ioo t s from ⟨h,hu⟩))
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hs (show sInf S < s from hs')
  apply hu
  apply tendsto_nhds_unique_of_frequently_eq (hx.isRightContinuous u).tendsto (hy.isRightContinuous u).tendsto
  apply frequently_iff.mpr
  intro A hA
  obtain ⟨v,hv,hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hA
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between
    (show u < min v s from lt_min hv hu')
  exact ⟨_,hsub' ⟨hj.1,(lt_min_iff.mp hj.2).1⟩,hinv j _ (half_pos hd)
    (fun w hw => hlow w (hw.trans_lt (lt_min_iff.mp hj.2).2))⟩

/-- Indistinguishability among all local solutions. No sign or moment
condition is imposed on the competing solution. -/
theorem SolvesDD.unique (hy : ξ.SolvesDD R Y) (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = ξ.ddProcess R M t ω := by
  have hh := hR.doleansDade_equation hn h2 hM ha hc
  filter_upwards [hy.paths,hh.paths,hc,hR.ddClock_integrable hn h2,
    ae_all_iff.mpr fun j => dense_inverse hy hR hn h2 hM (denseSeq ℝ≥0 j)]
    with ω h h' hm hi hd
  have hz : IsCadlag (fun t => ξ.ddLog R M t ω) := hm.sub (rawPath_cadlag hi)
  suffices ∀ t, ξ.ddProcess R M t ω = Y t ω from fun t => (this t).symm
  apply continue_inverse h'.2.1 h.2.1 _
    (h'.1.trans h.1.symm) _ (fun j δ hδ hb => (hd j δ hδ hb).symm)
  · intro b
    obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hz
      (isCompact_Icc (a := 0) (b := b))).exists_norm_le
    refine ⟨exp (-B),exp_pos _,fun t ht => exp_le_exp.mpr ?_⟩
    exact (abs_le.mp (hB _ ⟨t,⟨bot_le,ht⟩,rfl⟩)).1
  · intro t ht he
    rw [h'.2.2 t ht,h.2.2 t ht,he]

theorem RealPredictable.exists_unique_doleansDade (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ M, (∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) ∧ Martingale M ξ.F P ∧
      ξ.SolvesDD R (ξ.ddProcess R M) ∧
      ∀ Y, ξ.SolvesDD R Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = ξ.ddProcess R M t ω := by
  obtain ⟨M,hm,ha,hp,_⟩ := hR.exists_marked_process h2
  have hc := hp.mono fun _ h => h.2.1
  exact ⟨M,hm,hR.marked_martingale h2 hm ha,hR.doleansDade_equation hn h2 hm ha hc,
    fun _ hy => hy.unique hR hn h2 hm ha hc⟩

end LevyIntegration.Noise
