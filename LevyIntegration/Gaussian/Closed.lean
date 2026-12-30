module

public import LevyIntegration.Gaussian.Maximal

@[expose] public section

/-! # Closure of continuous versions under local Daniell approximation

Only the approximating processes need regular paths. The comparison
at a bounded stopping time uses the integral of the stopped limiting
field without evaluating an arbitrary version at a random time.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

private theorem cap_triangle (x y : ℝ) :
    min 1 ‖y-x‖ₑ ≤ min 1 ‖x‖ₑ + min 1 ‖y‖ₑ := by
  rcases le_total 1 ‖x‖ₑ with hx | hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 ‖y‖ₑ with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right hx,min_eq_right hy,add_comm]
  exact (min_le_right _ _).trans eNorm_sub_le

omit m in
theorem upTo_sub (t : ℝ≥0) (H G : Field d Ω) :
    upTo t (H-G) = upTo t H - upTo t G := by
  funext z
  simp only [upTo,indicator,Pi.sub_apply]
  split <;> simp

omit m in
theorem stopAt_sub (τ : Ω → WithTop ℝ≥0) (H G : Field d Ω) :
    stopAt τ (H-G) = stopAt τ H - stopAt τ G := by
  funext z
  simp only [stopAt,indicator,Pi.sub_apply]
  split <;> simp

private theorem comparison {F : Field d Ω} (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) (hx : W.IsProcess F X) (hy : W.IsProcess G Y)
    (hr : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hs : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω - Y t ω|} ≤
      (W.rule.mean (upTo n (H-F)) + W.rule.mean (upTo n (H-G))) /
        min 1 (ENNReal.ofReal ε) := by
  have ha : Adapted ξ.F (X-Y) := fun t => (hx.adapted t).sub (hy.adapted t)
  have hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (X-Y) t ω) := by
    filter_upwards [hr,hs] with ω h₁ h₂
    exact fun _ => (h₁.sub h₂).continuousWithinAt
  refine maximal_of_capped (ξ := ξ) ha hc n hε fun τ hτ => ?_
  have xu := (hx.stopped hτ (hr.mono fun _ h _ => h.continuousWithinAt)).value n
  have yu := (hy.stopped hτ (hs.mono fun _ h _ => h.continuousWithinAt)).value n
  obtain ⟨I,hi⟩ := W.exists_local ((hp.stopAt hτ).upTo n) (he.stopAt τ n)
  have hu := hi.sub xu
  have hv := hi.sub yu
  rw [← upTo_sub,← stopAt_sub] at hu hv
  refine ⟨xu.aemeasurable.sub yu.aemeasurable,?_⟩
  let U := stoppedProcess X τ n
  let V := stoppedProcess Y τ n
  calc
    _ ≤ ∫⁻ ω, min 1 ‖(I-U) ω‖ₑ + min 1 ‖(I-V) ω‖ₑ ∂P := by
      apply lintegral_mono
      intro ω
      have h := cap_triangle (I ω - U ω) (I ω - V ω)
      rw [sub_sub_sub_cancel_left] at h
      exact h
    _ ≤ _ := by
      rw [lintegral_add_left' (aemeasurable_const.min hu.aemeasurable.eNorm)]
      exact add_le_add (hu.mean_bound.trans (W.rule.mean_mono (upTo_stopAt_le _ _ _)))
        (hv.mean_bound.trans (W.rule.mean_mono (upTo_stopAt_le _ _ _)))

/-- Local convergence of integrands in the Gaussian Daniell mean gives a
continuous process and a subsequence converging locally uniformly. -/
theorem continuous_of_limit (hp : ξ.Predictable H) (he : LocallyFiniteEnergy H P)
    {F : ℕ → Field d Ω} {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hz : ∀ j, W.IsProcess (F j) (Z j))
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => Z j t ω))
    (hm : ∀ t, Tendsto (fun j => W.rule.mean (upTo t (H - F j))) atTop (𝓝 0)) :
    ∃ Y, W.IsProcess H Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ n : ℕ,
        TendstoUniformlyOn (fun j t => Z (k j) t ω) (fun t => Y t ω) atTop (Iio (n:ℝ≥0)) := by
  have ha : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun ij : ℕ × ℕ => P {ω | ∃ t : ℝ≥0, t < n ∧
        ε < |Z ij.1 t ω - Z ij.2 t ω|}) atTop (𝓝 0) := by
    intro n ε hε
    have hd := lt_min (show (0:ℝ≥0∞) < 1 from zero_lt_one) (ENNReal.ofReal_pos.mpr hε)
    have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have hg : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have hl := ENNReal.Tendsto.mul_const (((hm n).comp hf).add ((hm n).comp hg))
      (b := (min 1 (ENNReal.ofReal ε))⁻¹) (.inr (ENNReal.inv_ne_top.mpr hd.ne'))
    rw [zero_add,zero_mul] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => bot_le) (fun ij => ?_)
    simpa only [div_eq_mul_inv,Function.comp_apply] using
      comparison hp he (hz ij.1) (hz ij.2) (hc ij.1) (hc ij.2) n hε
  obtain ⟨k,hk,Y,hy⟩ := exists_uniform_subseq Z ha
  refine ⟨Y,⟨hp,fun t => ?_⟩,?_,k,hk,hy⟩
  · obtain ⟨I,hi⟩ := W.exists_local (hp.upTo t) (he t)
    have hl := hi.tendsto_of_mean (fun j => (hz j).value t)
      (by simpa only [upTo_sub] using hm t)
    obtain ⟨l,hl',hae⟩ := (hl.comp hk.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨n,hn⟩ := exists_nat_gt t
    apply hi.congr
    filter_upwards [hae,hy] with ω hω hu
    exact tendsto_nhds_unique hω (((hu n).tendsto_at hn).comp hl'.tendsto_atTop)
  filter_upwards [hy,ae_all_iff.mpr hc] with ω hu hω
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ((hu n).continuousOn (Frequently.of_forall fun j =>
    (hω (k j)).continuousOn)).continuousAt (Iio_mem_nhds hn)

end LevyIntegration.Noise.GaussianWhite
