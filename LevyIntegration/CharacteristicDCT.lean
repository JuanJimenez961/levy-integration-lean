module

public import LevyIntegration.BasicTheory
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Dominated convergence for the Lévy characteristic

Scaling a jump by a factor of absolute value at most one produces no
cutoff correction on jumps of size at most one. The correction on larger
jumps is bounded by one. This controls both the change in drift and the
limit at zero using only the Lévy measure condition.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem scaled_sq_le {c : ℝ} (hc : |c| ≤ 1) (z : ℝ) :
    (min 1 ‖c*z‖ₑ) ^ (2:ℝ) ≤ (min 1 ‖z‖ₑ) ^ (2:ℝ) := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply min_le_min le_rfl
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hc)

private theorem scale_correction_le {c : ℝ} (hc : |c| ≤ 1) (z : ℝ) :
    ‖χ (c*z) - c * χ z‖ₑ ≤ (min 1 ‖z‖ₑ) ^ (2:ℝ) := by
  by_cases hz : |z| ≤ 1
  · have hx : |c*z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hz
    simp only [χ, ite_eq_left hx, ite_eq_left hz, sub_self, eNorm_zero, zero_le]
  · have he : 1 ≤ ‖z‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge hz)
    rw [show χ z = 0 from ite_eq_right hz, mul_zero, sub_zero,
      min_eq_left he, ENNReal.one_rpow, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_χ_le_one _)

theorem drift_scale (ξ : Noise d P) (c h : ℝ) :
    ξ.drift (c*h) = c * ξ.drift h + ∫ z, χ (c*(h*z)) - c * χ (h*z) ∂ξ.ν := by
  have he : (∫ z, χ (c*(h*z)) - c * χ (h*z) ∂ξ.ν) =
      (∫ z, χ ((c*h)*z) - (c*h) * χ z ∂ξ.ν) -
      c * ∫ z, χ (h*z) - h * χ z ∂ξ.ν := by
    rw [← integral_const_mul, ← integral_sub (ξ.drift_integrable (c*h))
      ((ξ.drift_integrable h).const_mul c)]
    apply integral_congr_ae
    filter_upwards with z
    rw [mul_assoc c h z]
    ring
  unfold drift
  rw [he]
  ring

theorem characteristic_scale_le (ξ : Noise d P) {c : ℝ} (hc : |c| ≤ 1) (h : ℝ) :
    ξ.characteristic (c*h) ≤ 2 * ξ.characteristic h := by
  have h₁ : ‖ξ.drift (c*h)‖ₑ ≤ ‖ξ.drift h‖ₑ + scaledMoment ξ.ν 2 h := by
    rw [ξ.drift_scale]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [eNorm_mul]
      apply mul_le_of_le_one_left'
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hc
    · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      exact lintegral_mono fun z => scale_correction_le hc (h*z)
  have h₂ : scaledMoment ξ.ν 2 (c*h) ≤ scaledMoment ξ.ν 2 h := by
    apply lintegral_mono
    intro z
    dsimp only
    rw [mul_assoc]
    exact scaled_sq_le hc _
  rw [two_mul]
  exact add_le_add h₁ (h₂.trans le_add_self)

theorem characteristic_le_two_mul (ξ : Noise d P) {l h : ℝ} (hb : |l| ≤ |h|) :
    ξ.characteristic l ≤ 2 * ξ.characteristic h := by
  by_cases hh : h = 0
  · have hl : l = 0 := abs_nonpos_iff.mp (by simpa [hh] using hb)
    simp [hh,hl,ξ.characteristic_zero]
  have hc : |l/h| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hh)).mpr hb
  simpa only [div_mul_cancel₀ l hh] using ξ.characteristic_scale_le hc h

theorem admissible_mono (ξ : Noise d P) {H G : Field d Ω} (hH : ξ.admissible H)
    (hb : ∀ z, |G z| ≤ |H z|) : ξ.admissible G := by
  filter_upwards [hH] with ω hω
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h2 hω) ?_
  rw [← lintegral_const_mul' _ _ h2]
  exact lintegral_mono fun y => ξ.characteristic_le_two_mul (hb (y,ω))

private theorem cutoff_tendsto_zero (z : ℝ) :
    Tendsto (fun c : ℝ => χ (c*z)) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun c : ℝ => c*z) (𝓝 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun c : ℝ => c) (𝓝 0) (𝓝 0) from tendsto_id).mul_const z)
  refine ht.congr' ?_
  filter_upwards [ht.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with c hc
  exact (ite_eq_left hc.le).symm

/-- The discontinuities of the cutoff at ±1 do not affect the limit at zero. -/
theorem tendsto_characteristic_zero (ξ : Noise d P) :
    Tendsto ξ.characteristic (𝓝 0) (𝓝 0) := by
  let M := fun (c z : ℝ) => ‖χ (c*z) - c * χ z‖ₑ + (min 1 ‖c*z‖ₑ) ^ (2:ℝ)
  let D := fun z : ℝ => 2 * (min 1 ‖z‖ₑ) ^ (2:ℝ)
  have hD : (∫⁻ z, D z ∂ξ.ν) ≠ ∞ := by
    have h2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    unfold D
    rw [lintegral_const_mul' _ _ h2]
    exact ENNReal.mul_ne_top h2 ξ.levy
  have hm (c : ℝ) : Measurable (fun z => χ (c*z) - c * χ z) :=
    (measurable_χ.comp (measurable_const.mul measurable_id)).sub (measurable_const.mul measurable_χ)
  have hmM (c : ℝ) : Measurable (M c) := (hm c).eNorm.add
    ((measurable_const.min (measurable_const.mul measurable_id).eNorm).pow_const _)
  have hi : Tendsto (fun c => ∫⁻ z, M c z ∂ξ.ν) (𝓝 0) (𝓝 0) := by
    suffices hi' : Tendsto (fun c => ∫⁻ z, M c z ∂ξ.ν) (𝓝 0)
        (𝓝 (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂ξ.ν)) by simpa using hi'
    refine tendsto_lintegral_filter_of_dominated_convergence D
      (Eventually.of_forall hmM) ?_ hD (ae_of_all _ fun z => ?_)
    · filter_upwards [continuous_abs.continuousAt.eventually
        (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))] with c hc
      filter_upwards with z
      unfold D
      rw [two_mul]
      exact add_le_add (scale_correction_le hc.le z) (scaled_sq_le hc.le z)
    · have ht : Tendsto (fun c : ℝ => c) (𝓝 0) (𝓝 0) := tendsto_id
      have h₁ := ((cutoff_tendsto_zero z).sub (ht.mul_const (χ z))).eNorm
      have h₂ := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min (ht.mul_const z).eNorm
      simpa [M, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)] using
        h₁.add (h₂.ennrpow_const 2)
  have hb : Tendsto (fun c : ℝ => ‖ξ.b*c‖ₑ) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun c : ℝ => c) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (ht.const_mul ξ.b).eNorm
  have hs := hb.add hi
  rw [zero_add] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => bot_le) (fun c => ?_)
  unfold M characteristic drift scaledMoment
  rw [lintegral_add_left (hm c).eNorm, ← add_assoc]
  exact add_le_add_left ((eNorm_add_le _ _).trans
    (add_le_add_right (eNorm_integral_le_lintegral_eNorm _) _)) _

/-- Pathwise dominated convergence of the characteristic integrals. -/
theorem characteristic_dct (ξ : Noise d P) {H : Field d Ω} {F : ℕ → Field d Ω}
    (hH : ξ.Predictable H) (ha : ξ.admissible H) (hF : ∀ j, ξ.Predictable (F j))
    (hb : ∀ j z, |F j z| ≤ |H z|) (ht : ∀ z, Tendsto (fun j => F j z) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun j => ∫⁻ y, ξ.characteristic (F j (y,ω)) ∂base d)
      atTop (𝓝 0) := by
  filter_upwards [ha] with ω hω
  have hm : Measurable (fun y => ξ.characteristic (H (y,ω))) :=
    ξ.measurable_characteristic.comp (hH.measurable.comp measurable_prodMk_right)
  have hdom : (∫⁻ y, 2 * ξ.characteristic (H (y,ω)) ∂base d) ≠ ∞ := by
    rw [lintegral_const_mul _ hm]
    exact ENNReal.mul_ne_top (by norm_num) hω
  suffices h : Tendsto (fun j => ∫⁻ y, ξ.characteristic (F j (y,ω)) ∂base d)
      atTop (𝓝 (∫⁻ _ : ST d, (0:ℝ≥0∞) ∂base d)) by simpa using h
  exact tendsto_lintegral_of_dominated_convergence (fun y => 2 * ξ.characteristic (H (y,ω)))
    (fun j => ξ.measurable_characteristic.comp ((hF j).measurable.comp measurable_prodMk_right))
    (fun j => ae_of_all _ fun y => ξ.characteristic_le_two_mul (hb j (y,ω)))
    hdom (ae_of_all _ fun y => ξ.tendsto_characteristic_zero.comp (ht (y,ω)))

end LevyIntegration.Noise
