module

public import LevyIntegration.DoleansDade.Equation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! # The inverse equation on intervals bounded away from zero -/

open MeasureTheory Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

theorem IsLocalMarkedIntegral.locality {F : MarkField d Ω} {X : ℝ≥0 → Ω → ℝ}
    (hi : ξ.IsLocalMarkedIntegral F X) (hR : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ a, markTime a ∈ Ioc 0 (t:ℝ) → F ω a = R ω a) → X t ω = M t ω := by
  obtain ⟨_,_,_,U,Y,hu,hq,hy,_,_,he⟩ := hi
  filter_upwards [he,ae_all_iff.mpr fun n =>
    (hu n).marked_locality hR (hq n) h2 (hy n) hM t] with ω h hk
  intro hf
  obtain ⟨n,hn,hn'⟩ := (h t).exists
  rw [← hn' t le_rfl]
  exact hk n fun a ha => (hn a ha).trans (hf a ha)

/-- Smooth removal of the logarithmic singularity below a positive threshold. -/
theorem logTest_exists {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ x, δ ≤ 1+x →
      f x = log (1+x) ∧ deriv f x = 1/(1+x) := by
  let φ : ContDiffBump (-1:ℝ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let f := fun x => (1-φ x) * log (1+x)
  refine ⟨f,contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx => ?_⟩
  · by_cases h : 1 + x = 0
    · have he : x = -1 := by linarith
      subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [φ.eventuallyEq_one] with y hy
      change φ y = 1 at hy
      simp [f,hy]
    · exact (contDiffAt_const.sub φ.contDiffAt).mul
        ((contDiffAt_const.add contDiffAt_id).log h)
  · have he : f =ᶠ[𝓝 x] (fun y => log (1+y)) := by
      filter_upwards [lt_mem_nhds (show δ/2 - 1 < x by linarith)] with y hy
      have hz : φ.rOut ≤ dist y (-1) := by
        rw [Real.dist_eq]
        exact le_trans (show δ/2 ≤ y - -1 by linarith) (le_abs_self _)
      simp [f,φ.zero_of_le_dist hz]
    exact ⟨he.self_of_nhds,he.deriv_eq.trans
      (((hasDerivAt_id' x).const_add 1).log (by dsimp; linarith)).deriv⟩

variable {U : MarkField d Ω} {X Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}

omit m in
theorem dd_left_transfer (hc : IsCadlag (fun u => X u ω))
    (he : ∀ u ≤ t, X u ω = Y u ω - 1) {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    leftEval Y s ω = 1 + Function.leftLim (fun u => X u ω) s := by
  apply leftEval_eq_of_tendsto hs
  apply (tendsto_const_nhds.add (hc.tendsto_nhdsLT_leftLim s)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [he _ ((show u < s from hu).le.trans hst)]
  ring

theorem dd_jump_transfer (hc : IsCadlag (fun u => X u ω))
    (hj : ∀ u : ℝ≥0, Tendsto (fun v => X v ω) (𝓝[<] u)
      (𝓝 (X u ω - sliceValue (ξ.N ω) (U ω) u)))
    (he : ∀ u ≤ t, X u ω = Y u ω - 1)
    (hu : ∀ a, markTime a ∈ Ioc 0 (t:ℝ) → U ω a = leftMark d Y ω a * R ω a)
    {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    X s ω - Function.leftLim (fun u => X u ω) s =
      (1 + Function.leftLim (fun u => X u ω) s) * sliceValue (ξ.N ω) (R ω) s := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  nth_rw 1 [leftLim_eq_of_tendsto (hj s)]
  rw [sub_sub_cancel,← dd_left_transfer hc he hs hst,sliceValue,sliceValue,← integral_const_mul]
  apply setIntegral_congr_ae (measurable_markTime (measurableSet_singleton _))
  refine ae_of_all _ fun a ha => ?_
  change markTime a = (s:ℝ) at ha
  rw [hu a (by rw [ha]; exact ⟨hs,hst⟩),leftMark,ha,Real.toNNReal_coe]

omit m in
private theorem lower_left {δ : ℝ} (hc : IsCadlag (fun u => X u ω))
    (hb : ∀ u ≤ t, δ ≤ 1 + X u ω) {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    δ ≤ 1 + Function.leftLim (fun u => X u ω) s := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  apply ge_of_tendsto (tendsto_const_nhds.add (hc.tendsto_nhdsLT_leftLim s))
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hb _ ((show u < s from hu).le.trans hst)

set_option maxHeartbeats 550000 in
theorem dd_inverse_on_interval
    (hn : ∀ a, 0 ≤ R ω a) (hs : SimpleSample (ξ.N ω))
    (hi : Integrable (fun a => logGap (R ω a)) (ξ.N ω))
    (hc : IsCadlag (fun u => X u ω)) (hz : X 0 ω = 0)
    (hj : ∀ u : ℝ≥0, Tendsto (fun v => X v ω) (𝓝[<] u)
      (𝓝 (X u ω - sliceValue (ξ.N ω) (U ω) u)))
    (he : ∀ u ≤ t, X u ω = Y u ω - 1)
    (hu : ∀ a, markTime a ∈ Ioc 0 (t:ℝ) → U ω a = leftMark d Y ω a * R ω a)
    {δ : ℝ} (hd : 0 < δ) (hb : ∀ u ≤ t, δ ≤ Y u ω)
    {f : ℝ → ℝ} (hf : ∀ x, δ ≤ 1+x → f x = log (1+x) ∧ deriv f x = 1/(1+x))
    (hit : (∀ a, markTime a ∈ Ioc 0 (t:ℝ) → itoGradient f X U ω a = R ω a) →
      HasSum (fun s : ℝ => jumpRemainder f (Function.leftLim (fun r => X r ω) s.toNNReal)
        (pathJump (fun r => X r ω) t s)) (f (X t ω) - f (X 0 ω) - M t ω)) :
    Y t ω = ξ.ddProcess R M t ω := by
  have hl (u) (h : u ≤ t) : δ ≤ 1 + X u ω := by rw [he u h,add_sub_cancel]; exact hb u h
  have hk : ∀ a, markTime a ∈ Ioc 0 (t:ℝ) → itoGradient f X U ω a = R ω a := by
    intro a ha
    have h := Real.toNNReal_pos.mpr ha.1
    have h' := Real.toNNReal_le_iff_le_coe.mpr ha.2
    have hw := lower_left hc hl h h'
    rw [itoGradient,hu a ha,leftMark,leftMark,leftEval_eq_leftLim hc h,
      dd_left_transfer hc he h h',(hf _ hw).2]
    field_simp [ne_of_gt (hd.trans_le hw)]
  let S := markTime (d := d) ⁻¹' Ioc 0 (t:ℝ)
  have hm : MeasurableSet S := measurable_markTime measurableSet_Ioc
  have hsum : HasSum (fun s : ℝ => if s ∈ Ioc 0 (t:ℝ) then
      -logGap (sliceValue (ξ.N ω) (R ω) s) else 0) (-ξ.ddClock R t ω) := by
    rw [ddClock,rawPath,← integral_indicator hm]
    have hind : S.indicator (fun a => logGap (R ω a)) =
        fun a => if markTime a ∈ Ioc 0 (t:ℝ) then logGap (R ω a) else 0 := by
      funext a
      simp [S,indicator]
    have hhi := hi.indicator hm
    rw [hind] at hhi ⊢
    apply (hs.hasSum_slices (R ω) (fun s x => if s ∈ Ioc 0 (t:ℝ) then logGap x else 0)
      (by simp) hhi).neg.congr_fun
    intro s
    split <;> simp
  have hsum' := hit hk
  have hval : f (X t ω) - f (X 0 ω) - M t ω = -ξ.ddClock R t ω := by
    apply hsum'.unique
    apply hsum.congr_fun
    intro s
    by_cases h : s ∈ Ioc 0 (t:ℝ)
    · have hp := Real.toNNReal_pos.mpr h.1
      have ht := Real.toNNReal_le_iff_le_coe.mpr h.2
      have hw := lower_left hc hl hp ht
      have hdj := dd_jump_transfer hc hj he hu hp ht
      rw [Real.coe_toNNReal _ h.1.le] at hdj
      let l := Function.leftLim (fun u => X u ω) s.toNNReal
      let r := sliceValue (ξ.N ω) (R ω) s
      have hy : 1 + X s.toNNReal ω = (1+l)*(1+r) := by
        change X s.toNNReal ω - l = (1+l)*r at hdj
        linarith
      have hr : 0 ≤ r := integral_nonneg hn
      have hp' : 0 < 1 + l := hd.trans_le hw
      simp only [jumpRemainder,pathJump,ite_eq_left h,add_sub_cancel,
        (hf _ (hl _ ht)).1,(hf _ hw).1,(hf _ hw).2]
      rw [hy,Real.log_mul hp'.ne' (by positivity),hdj]
      change log (1+l) + log (1+r) - log (1+l) - 1/(1+l)*((1+l)*r) = -logGap r
      unfold logGap
      field_simp
      ring
    · simp [h,pathJump,jumpRemainder]
  rw [(hf _ (hl t le_rfl)).1,(hf _ (hl 0 bot_le)).1,hz,add_zero,log_one,
    sub_zero,he t le_rfl,add_sub_cancel] at hval
  rw [ddProcess,← show log (Y t ω) = M t ω - ξ.ddClock R t ω by linarith,
    exp_log (hd.trans_le (hb t le_rfl))]

end LevyIntegration.Noise
