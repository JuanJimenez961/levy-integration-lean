module

public import LevyIntegration.Kernel.Model

@[expose] public section

/-! # Pointwise bounds for the truncation correction -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}

variable {x y c : ℝ} {L : ℝ≥0∞}

theorem kernel_meas (B : ξ.KernelModel) (q : ST d × Ω) :
    Measurable (fun z => B.K q.2 (q.1,z)) :=
  (B.mark_pred.path q.2).comp measurable_prodMk_left

@[simp] theorem driftAt_zero (B : ξ.KernelModel) (q : ST d × Ω) :
    B.driftAt q 0 = 0 := by simp [driftAt,χ]

@[simp] theorem jumpRate_zero (B : ξ.KernelModel) (q : ST d × Ω) :
    B.jumpRate q 0 = 0 := by simp [jumpRate]

@[simp] theorem rate_zero (B : ξ.KernelModel) (q : ST d × Ω) :
    B.rate q 0 = 0 := by simp [rate]

theorem rate_one (B : ξ.KernelModel) (q : ST d × Ω) :
    B.rate q 1 = ‖B.b q‖ₑ + ξ.markDensity cutSquare B.K q + markSquare (B.σ q) := by
  simp [rate,driftAt,jumpRate,markDensity]

theorem clip_scale (hL : 1 ≤ L) (hc : ‖c‖ₑ ≤ L) (x : ℝ) :
    cutSquare (c*x) ≤ L ^ 2 * cutSquare x := by
  unfold cutSquare
  rw [← ENNReal.rpow_two,← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [eNorm_mul,mul_min_of_nonneg _ _ (show 0 ≤ L from bot_le),mul_one]
  exact min_le_min hL (mul_le_mul' hc le_rfl)

theorem scaled_rate (B : ξ.KernelModel) (q : ST d × Ω) (x : ℝ)
    (hL : 1 ≤ L) (ht : L ≠ ∞) (hc : ‖c‖ₑ ≤ L) :
    B.jumpRate q (c*x) ≤ L ^ 2 * B.jumpRate q x := by
  unfold jumpRate
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ht)]
  exact lintegral_mono fun z => by rw [mul_assoc]; exact clip_scale hL hc _

theorem scaled_mark_finite {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : (∫⁻ z, cutSquare (f z) ∂ν) ≠ ∞) (x : ℝ) :
    (∫⁻ z, cutSquare (x * f z) ∂ν) ≠ ∞ := by
  let L := 1 + ‖x‖ₑ
  have hL : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2) hL) hf) ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hL)]
  exact lintegral_mono fun _ => clip_scale le_self_add le_add_self _

theorem jumpRate_finite (B : ξ.KernelModel) (q : ST d × Ω) (x : ℝ) :
    B.jumpRate q x ≠ ∞ :=
  scaled_mark_finite (f := fun z => B.K q.2 (q.1,z)) (B.levy q) x

theorem rate_finite (B : ξ.KernelModel) (q : ST d × Ω) (x : ℝ) :
    B.rate q x ≠ ∞ := ENNReal.add_ne_top.mpr
  ⟨ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,B.jumpRate_finite q x⟩,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top⟩

theorem correction_integrable_of_levy {ν : Measure ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hf : (∫⁻ z, cutSquare (f z) ∂ν) ≠ ∞) (x : ℝ) :
    Integrable (fun z => χ (x * f z) - x * χ (f z)) ν := by
  refine ⟨((measurable_χ.comp (measurable_const.mul hm)).sub
    (measurable_const.mul (measurable_χ.comp hm))).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def,lt_top_iff_ne_top]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (show ‖x‖ₑ ≠ ∞ from eNorm_ne_top) (scaled_mark_finite hf x),hf⟩) ?_
  have h : Measurable (fun z => cutSquare (f z)) := cutSquare_meas.comp hm
  rw [← lintegral_const_mul' _ _ eNorm_ne_top,← lintegral_add_right _ h]
  exact lintegral_mono fun _ => drift_correction_le _ _

theorem correction_integrable (B : ξ.KernelModel) (q : ST d × Ω) (x : ℝ) :
    Integrable (fun z => χ (x * B.K q.2 (q.1,z)) - x * χ (B.K q.2 (q.1,z))) ξ.ν :=
  correction_integrable_of_levy (B.kernel_meas q) (B.levy q) x

theorem correction_chain {ν : Measure ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hf : (∫⁻ z, cutSquare (f z) ∂ν) ≠ ∞) (c x : ℝ) :
    (∫ z, χ (c * (x * f z)) - c * χ (x * f z) ∂ν) =
      (∫ z, χ (c*x * f z) - c*x * χ (f z) ∂ν) -
      c * (∫ z, χ (x * f z) - x * χ (f z) ∂ν) := by
  rw [← integral_const_mul, ← integral_sub (correction_integrable_of_levy hm hf (c*x))
    ((correction_integrable_of_levy hm hf x).const_mul c)]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_assoc c x]
  ring

theorem driftAt_scale (B : ξ.KernelModel) (q : ST d × Ω) (c x : ℝ) :
    B.driftAt q (c*x) = c * B.driftAt q x +
      ∫ z, χ (c * (x * B.K q.2 (q.1,z))) - c * χ (x * B.K q.2 (q.1,z)) ∂ξ.ν := by
  have he := correction_chain (B.kernel_meas q) (B.levy q) c x
  unfold driftAt
  rw [he]
  ring

end KernelModel
end LevyIntegration.Noise
