module

public import LevyIntegration.Process.Marked

@[expose] public section

/-! # Locally uniform approximation and jumps of the compensated L² process -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω}

def markCutoff (ξ : Noise d P) (R : MarkField d Ω) (j : ℕ) (t : ℝ≥0) :=
  ξ.centered (markUpTo t (retain R j))

private theorem markStop_first (τ : Ω → WithTop ℝ≥0)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    (∫⁻ ω, ∫⁻ a, ‖markStop τ R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
  unfold markStop
  rw [indicator_apply]
  split <;> simp

private theorem markCutoff_eval (R : MarkField d Ω) (j : ℕ) {τ : Ω → WithTop ℝ≥0}
    {ω : Ω} (ht : τ ω ≠ ⊤) (ξ : Noise d P) :
    ξ.markCutoff R j (τ ω).untopA ω = ξ.centered (markStop τ (retain R j)) ω := by
  have he : markUpTo (τ ω).untopA (retain R j) ω = markStop τ (retain R j) ω := by
    funext a
    simp only [markUpTo, markStop, indicator, mem_preimage, mem_Ioc,
      mem_ofPred_eq, ← Real.toNNReal_le_iff_le_coe, WithTop.le_untopA_iff ht]
    split_ifs <;> rfl
  simp only [markCutoff, centered, he]

theorem RealPredictable.markCutoff_ucp (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun ij : ℕ × ℕ => P {ω | ∃ t : ℝ≥0, t < n ∧
      ε < |ξ.markCutoff R ij.1 t ω - ξ.markCutoff R ij.2 t ω|}) atTop (𝓝 0) := by
  have h1 := fun j => retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) j hf
  have hp j := hR.truncate j
  have hs j := (hp j).integrable_sample (h1 j)
  have ha j := (hp j).centered_adapted (hs j)
  have hr j : ∀ᵐ ω ∂P, IsRightContinuous (fun t => ξ.markCutoff R j t ω) := by
    filter_upwards [hs j,(hp j).integrable_path (h1 j)] with ω hω hi
    exact fun t => (centered_right hi hω t).mono Ioi_subset_Ici_self
  have hpos := (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne'
  have ht := ENNReal.Tendsto.mul_const (retainedGap_tendsto hR hf)
    (b := (ENNReal.ofReal (ε^2))⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr hpos))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  rintro ⟨i,j⟩
  let X := fun t ω => ξ.markCutoff R i t ω - ξ.markCutoff R j t ω
  have had : Adapted ξ.F X := fun t => (ha i t).sub (ha j t)
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω) := by
    filter_upwards [hr i,hr j] with ω hi hj using fun t => (hi t).sub (hj t)
  apply maximal_lt (ξ := ξ) had hrc
  intro τ hτ hb
  have hne ω := (hb ω).trans_lt (WithTop.coe_lt_top _)
  simp only [X, markCutoff_eval R _ (hne _).ne ξ]
  let F := fun k => Noise.markStop τ (retain R k)
  have hm k := (hp k).markStop hτ
  have hi k := markStop_first τ (h1 k)
  have hg : (∫⁻ ω, ∫⁻ a, ‖F i ω a - F j ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≤
      ξ.retainedGap R i j := by
    refine lintegral_mono fun ω => lintegral_mono fun a => ?_
    simp only [F, Noise.markStop, indicator]
    split <;> simp
  have hy := (ξ.centered_aemeasurable (hm i) (hi i)).sub
    (ξ.centered_aemeasurable (hm j) (hi j))
  have h := meas_ge_le_lintegral_div (hy.eNorm.pow_const (2:ℝ)) hpos ENNReal.ofReal_ne_top
  rw [← div_eq_mul_inv]
  refine (measure_mono ?_).trans (h.trans (ENNReal.div_le_div_right
    ((centered_difference_le (hm i) (hm j) (hi i) (hi j)).trans hg) _))
  intro ω hw
  change ENNReal.ofReal (ε^2) ≤ ‖ξ.centered (F i) ω - ξ.centered (F j) ω‖ₑ ^ (2:ℝ)
  rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ he.le (le_of_lt hw) 2)

theorem sliceValue_eventually_retain {μ : Measure (Mark d)} (h : SimpleSample μ)
    (q : Mark d → ℝ) (t : ℝ) :
    ∀ᶠ j : ℕ in atTop, sliceValue μ (fun a => above j (q a)) t = sliceValue μ q t := by
  by_cases ht : t ∈ markTime '' {a | μ {a} ≠ 0}
  · obtain ⟨a,ha,rfl⟩ := ht
    simp only [h.sliceValue_at _ _ ha]
    exact eventually_above _
  · simp [sliceValue, Measure.restrict_eq_zero.mpr (h.slice_null ht)]

theorem markUpTo_second (t : ℝ≥0)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    (∫⁻ ω, ∫⁻ a, ‖markUpTo t R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
  classical
  unfold markUpTo
  rw [indicator_apply]
  split <;> simp

/-- One càdlàg modification with all jumps identified simultaneously.
The left-limit statement is written as convergence to M(t) minus the mark. -/
theorem RealPredictable.exists_marked_process (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) ∧
      Adapted ξ.F M ∧ (∀ᵐ ω ∂P, M 0 ω = 0 ∧ IsCadlag (fun t => M t ω) ∧
        ∀ t : ℝ≥0, Tendsto (fun s => M s ω) (𝓝[<] t)
          (𝓝 (M t ω - sliceValue (ξ.N ω) (R ω) t))) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ n : ℕ,
        TendstoUniformlyOn (fun j t => ξ.markCutoff R (k j) t ω) (fun t => M t ω)
          atTop (Iio (n:ℝ≥0)) := by
  let _ := ξ.isProbability
  let _ := ξ.complete
  obtain ⟨k,hk,M,hM⟩ := exists_uniform_subseq _ (hR.markCutoff_ucp hf)
  have h1 := fun j => retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) j hf
  have hs j := (hR.truncate j).integrable_sample (h1 j)
  have ht (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun i => ξ.markCutoff R (k i) t ω)
      atTop (𝓝 (M t ω)) := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact hM.mono fun _ hu => (hu n).tendsto_at hn
  refine ⟨M, ?_, ?_, ?_, k, hk, hM⟩
  · intro t
    have hp := hR.markUpTo t
    have h2 := markUpTo_second t hf
    obtain ⟨I,hI⟩ := exists_compensated hp h2
    obtain ⟨j,hj,hl⟩ := ((hI.converges hp h2).comp hk.tendsto_atTop).exists_seq_tendsto_ae
    apply hI.congr_right
    filter_upwards [ht t,hl] with ω hu hv
    simp only [markCutoff,markUpTo_retain] at hu
    exact tendsto_nhds_unique hv (hu.comp hj.tendsto_atTop)
  · intro t
    have hm : Measurable[ξ.F t] (fun ω => liminf (fun i => ξ.markCutoff R (k i) t ω) atTop) := by
      have ha := fun i => (hR.truncate (k i)).centered_adapted (hs (k i)) t
      let : MeasurableSpace Ω := ξ.F t
      exact Measurable.liminf ha
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (hm hA) (μ := P)
    apply EventuallyEq.preimage
    exact (ht t).mono fun _ h => h.liminf_eq.symm
  · filter_upwards [hM, ξ.ae_simpleSample, ae_all_iff.mpr hs,
      ae_all_iff.mpr fun j => (hR.truncate j).integrable_path (h1 j)] with ω hu ha hω hi
    have both (t : ℝ≥0) : ContinuousWithinAt (fun s => M s ω) (Ici t) t ∧
        Tendsto (fun s => M s ω) (𝓝[<] t) (𝓝 (M t ω - sliceValue (ξ.N ω) (R ω) t)) := by
      obtain ⟨n,hn⟩ := exists_nat_gt t
      have hunif (s : Set ℝ≥0) := (hu n).tendstoUniformlyOnFilter.mono_right
        (show 𝓝[s] t ≤ 𝓟 (Iio (n:ℝ≥0)) from nhdsWithin_le_nhds.trans
          (le_principal_iff.mpr (Iio_mem_nhds hn)))
      refine ⟨(hunif (Ici t)).tendsto_of_eventually_tendsto
        (Eventually.of_forall fun j => centered_right (hi (k j)) (hω (k j)) t)
        ((hu n).tendsto_at hn), ?_⟩
      apply (hunif (Iio t)).tendsto_of_eventually_tendsto
        (L := fun j => ξ.markCutoff R (k j) t ω - sliceValue (ξ.N ω) (retain R (k j) ω) t)
        (Eventually.of_forall fun j => centered_left (hi (k j)) (hω (k j)) t)
      apply ((hu n).tendsto_at hn).sub
      apply tendsto_const_nhds.congr'
      filter_upwards [hk.tendsto_atTop.eventually (sliceValue_eventually_retain ha (R ω) t)]
        with i he using he.symm
    refine ⟨?_, ⟨fun t => (both t).1.mono Ioi_subset_Ici_self, fun t => ⟨_,(both t).2⟩⟩,
      fun t => (both t).2⟩
    apply tendsto_nhds_unique ((hu 1).tendsto_at (show (0:ℝ≥0) < ↑(1:ℕ) by simp))
    simp [markCutoff, centered, Noise.markUpTo]

end LevyIntegration.Noise
