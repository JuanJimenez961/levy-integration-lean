module

public import LevyIntegration.DoleansDade.Finite

@[expose] public section

/-! # Approximation of the logarithm of the stochastic exponential -/

open MeasureTheory Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

omit m in
theorem retained_positive (hn : ∀ ω a, 0 ≤ R ω a) (j : ℕ) (ω : Ω) (a : Mark d) :
    0 ≤ retain R j ω a := by
  unfold retain above
  split
  · exact hn ω a
  · exact le_rfl

theorem ddClock_limit (ξ : Noise d P) {ω : Ω}
    (hR : ξ.RealPredictable R) (hi : Integrable (fun a => logGap (R ω a)) (ξ.N ω))
    (t : ℝ≥0) : Tendsto (fun j => ξ.ddClock (retain R j) t ω) atTop (𝓝 (ξ.ddClock R t ω)) := by
  apply tendsto_integral_of_dominated_convergence (fun a => ‖logGap (R ω a)‖)
  · exact fun j => (measurable_logGap.comp ((hR.truncate j).path ω)).aestronglyMeasurable
  · exact hi.norm.restrict
  · intro j
    refine ae_of_all _ fun a => ?_
    unfold retain above
    split <;> simp
  · refine ae_of_all _ fun a => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_above (R ω a)] with j hj
    simp only [retain,hj]

theorem RealPredictable.ddLog_adapted (hR : ξ.RealPredictable R)
    (ha : Adapted ξ.F M)
    (hi : ∀ᵐ ω ∂P, Integrable (fun a => logGap (R ω a)) (ξ.N ω)) :
    Adapted ξ.F (ξ.ddLog R M) := by
  intro t
  have hm := (hR.realtest measurable_logGap).raw_adapted hi t
  simp only [Noise.markUpTo, integral_indicator (measurable_markTime measurableSet_Ioc)] at hm
  exact (ha t).sub hm

/-- One common full-measure event controls the logarithm, its predictable
left limits, and the ranges of all sufficiently fine truncations. -/
theorem RealPredictable.ddLog_approximation (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P,
      let Z := ξ.ddLog R M
      let X := fun n => ξ.ddRawLog (retain R (k n))
      IsCadlag (fun t => Z t ω) ∧
      (∀ t, Tendsto (fun n => X n t ω) atTop (𝓝 (Z t ω))) ∧
      (∀ t, 0 < t → Tendsto (fun n => leftEval (X n) t ω) atTop (𝓝 (leftEval Z t ω))) ∧
      ∀ b : ℝ≥0, ∃ A : ℝ, (∀ u ≤ b, ‖Z u ω‖ ≤ A) ∧
        ∀ᶠ n in atTop, ∀ u ≤ b, ‖X n u ω‖ ≤ A := by
  obtain ⟨k,hk,hm⟩ := hR.marked_approximation h2 hM (hc.mono fun _ h => h.isRightContinuous)
  have h1 n := retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) (k n) h2
  have hu n := hR.truncate (k n)
  refine ⟨k,hk,?_⟩
  filter_upwards [hm,hR.ddClock_integrable hn h2,ξ.ae_simpleSample,
    ae_all_iff.mpr fun n => (hu n).integrable_sample (h1 n),
    ae_all_iff.mpr fun n => (hu n).integrable_path (h1 n)] with ω hp hi hs hr hj
  intro Z X
  have hc' : IsCadlag (fun t => Z t ω) := hp.2.1.sub (rawPath_cadlag hi)
  have hx (t) : Tendsto (fun n => X n t ω) atTop (𝓝 (Z t ω)) :=
    ((hp.2.2.2 t).tendsto_at self_mem_Iic).sub
      ((ξ.ddClock_limit hR hi t).comp hk.tendsto_atTop)
  have hdom (n) (a : Mark d) : ‖logGap (retain R (k n) ω a)‖ ≤ ‖logGap (R ω a)‖ := by
    unfold retain above
    split <;> simp
  have hi' n : Integrable (fun a => logGap (retain R (k n) ω a)) (ξ.N ω) :=
    hi.mono (measurable_logGap.comp ((hu n).path ω)).aestronglyMeasurable
      (ae_of_all _ (hdom n))
  refine ⟨hc',hx,?_,?_⟩
  · intro t ht
    have hl n := leftEval_eq_of_tendsto (M := X n) ht
      (ddLog_left hs (hi' n) (centered_left (hj n) (hr n)) t)
    rw [leftEval_eq_of_tendsto (M := Z) ht (ddLog_left hs hi hp.2.2.1 t)]
    simp only [hl]
    apply (hx t).sub
    apply tendsto_const_nhds.congr'
    filter_upwards [hk.tendsto_atTop.eventually (sliceValue_eventually_retain hs (R ω) t)]
      with n hn'
    exact congrArg (fun x => log (1+x)) hn'.symm
  · intro b
    obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hp.2.1
      (isCompact_Icc (a := 0) (b := b))).exists_norm_le
    let C := ∫ a, ‖logGap (R ω a)‖ ∂ξ.N ω
    have hbound (u) (hu : u ≤ b) : ‖M u ω‖ ≤ B := hB _ ⟨u,⟨bot_le,hu⟩,rfl⟩
    have bound (q : Mark d → ℝ) (hq : ∀ a, ‖q a‖ ≤ ‖logGap (R ω a)‖) (u) :
        ‖rawPath (ξ.N ω) q u‖ ≤ C := by
      rw [rawPath, ← integral_indicator (measurable_markTime measurableSet_Ioc)]
      refine norm_integral_le_of_norm_le hi.norm (ae_of_all _ fun a => ?_)
      classical
      rw [indicator_apply]
      split
      · exact hq a
      · simp
    refine ⟨B+1+C,fun u hu => (norm_sub_le _ _).trans (add_le_add
      ((hbound u hu).trans (by linarith)) (bound _ (fun _ => le_rfl) u)),?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hp.2.2.2 b) 1 zero_lt_one] with n hn'
    intro u hu
    have he := hn' u hu
    rw [dist_comm,dist_eq_norm] at he
    refine (norm_sub_le _ _).trans (add_le_add ?_ (bound _ (hdom n) u))
    exact (norm_le_norm_sub_add (ξ.markCutoff R (k n) u ω) (M u ω)).trans
      (by linarith [hbound u hu])

end LevyIntegration.Noise
