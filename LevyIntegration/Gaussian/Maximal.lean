module

public import LevyIntegration.Gaussian.Process

@[expose] public section

/-! # Maximal estimates using the Daniell mean

The bound is uniform over stopping times. It uses outer probability
and makes no measurability assumption on the sample supremum.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ}

omit m in
theorem upTo_stopAt_le (τ : Ω → WithTop ℝ≥0) (H : Field d Ω) (t : ℝ≥0) (z : ST d × Ω) :
    |upTo t (stopAt τ H) z| ≤ |upTo t H z| := by
  unfold upTo
  by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ (t : ℝ)
  · simp only [indicator,mem_ofPred_eq,h]
    exact abs_indicator_le _ _ _
  · simp [indicator,h]

theorem maximal_of_capped (ha : Adapted ξ.F X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (n : ℕ) {ε : ℝ} (he : 0 < ε)
    {b : ℝ≥0∞} (h : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
      AEMeasurable (stoppedProcess X τ n) P ∧
      (∫⁻ ω, min 1 ‖stoppedProcess X τ n ω‖ₑ ∂P) ≤ b) :
    P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω|} ≤ b / min 1 (ENNReal.ofReal ε) := by
  refine maximal_lt (ξ := ξ) ha hr n ε _ fun τ hτ hb => ?_
  let δ := min 1 (ENNReal.ofReal ε)
  have hd : 0 < δ := lt_min zero_lt_one (ENNReal.ofReal_pos.mpr he)
  have hf : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  obtain ⟨hm,hi⟩ := h τ hτ
  have hm' : AEMeasurable (fun ω => min 1 ‖stoppedProcess X τ n ω‖ₑ) P :=
    aemeasurable_const.min hm.eNorm
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hm' hd.ne' hf).trans
    (ENNReal.div_le_div_right hi _))
  intro ω hω
  change min 1 (ENNReal.ofReal ε) ≤ min 1 ‖stoppedProcess X τ n ω‖ₑ
  apply min_le_min le_rfl
  rw [Real.eNorm_eq_ofReal_abs,stoppedProcess,min_eq_right (hb ω)]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hω)

theorem IsIntegralProcess.maximal (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω|} ≤
      ξ.daniellMean (upTo n H) / min 1 (ENNReal.ofReal ε) := by
  refine maximal_of_capped (ξ := ξ) (hx.adapted hp) hr n he fun τ hτ => ?_
  have hi := hx.stopped hp hτ hr n
  have hu := (hp.stopAt hτ).upTo n
  exact ⟨hi.aemeasurable hu,ξ.integral_dominated_mean _ _ hu hi.1 (upTo_stopAt_le τ H n) hi⟩

namespace GaussianWhite

variable {W : ξ.GaussianWhite}

theorem IsProcess.maximal (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω|} ≤
      W.rule.mean (upTo n H) / min 1 (ENNReal.ofReal ε) := by
  refine maximal_of_capped (ξ := ξ) hx.adapted hr n he fun τ hτ => ?_
  have hi := (hx.stopped hτ hr).value n
  exact ⟨hi.aemeasurable,hi.mean_bound.trans (W.rule.mean_mono (upTo_stopAt_le τ H n))⟩

theorem IsProcess.ucp {F : ℕ → Field d Ω} {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hx : W.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hz : ∀ k, W.IsProcess (F k) (Z k))
    (hs : ∀ k, ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z k t ω))
    (n : ℕ) (hm : Tendsto (fun k => W.rule.mean (upTo n (H-F k))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun k => P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |Z k t ω - X t ω|}) atTop (𝓝 0) := by
  have hd := lt_min (show (0:ℝ≥0∞) < 1 from zero_lt_one) (ENNReal.ofReal_pos.mpr he)
  have hl := ENNReal.Tendsto.mul_const hm (b := (min 1 (ENNReal.ofReal ε))⁻¹)
    (.inr (ENNReal.inv_ne_top.mpr hd.ne'))
  rw [zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
    (fun k => ?_)
  have hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (X - Z k) t ω) := by
    filter_upwards [hr,hs k] with ω h1 h2
    exact fun t => (h1 t).sub (h2 t)
  simpa only [div_eq_mul_inv,Pi.sub_apply,abs_sub_comm (Z k _ _) (X _ _)] using
    (hx.sub (hz k)).maximal hc n he

end GaussianWhite
end LevyIntegration.Noise
