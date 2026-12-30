module

public import LevyIntegration.Kernel.Scaling

@[expose] public section

/-! # Convergence of the characteristic at the two truncation boundaries -/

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

theorem cut_mono {x y : ℝ} (h : |x| ≤ |y|) (z : ℝ) :
    cutSquare (x*z) ≤ cutSquare (y*z) := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine min_le_min le_rfl ?_
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_mul,abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (abs_nonneg z))

variable {u : ℕ → ℝ} {x b : ℝ}

private theorem rate_limit (B : ξ.KernelModel) (q : ST d × Ω)
    (hb : ∀ n, |u n| ≤ |b|) (hu : Tendsto u atTop (𝓝 x))
    (hc : ∀ z : ℝ, Tendsto (fun n => χ (u n * z)) atTop (𝓝 (χ (x*z)))) :
    Tendsto (fun n => B.rate q (u n)) atTop (𝓝 (B.rate q x)) := by
  let K := fun z => B.K q.2 (q.1,z)
  let D := fun z => ‖b‖ₑ * cutSquare (b*K z) + cutSquare (K z)
  have hm : Measurable K := B.kernel_meas q
  have hp (c : ℝ) : Measurable (fun z => cutSquare (c*K z)) :=
    cutSquare_meas.comp (measurable_const.mul hm)
  have md : Measurable D :=
    (measurable_const.mul (hp b)).add (cutSquare_meas.comp hm)
  have hD : (∫⁻ z, D z ∂ξ.ν) ≠ ∞ := by
    have hm' : Measurable (fun z => cutSquare (K z)) := cutSquare_meas.comp hm
    unfold D
    rw [lintegral_add_right _ hm',lintegral_const_mul' _ _ eNorm_ne_top]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top eNorm_ne_top
      (B.jumpRate_finite q b), B.levy q⟩
  have hd : Tendsto (fun n => B.driftAt q (u n)) atTop (𝓝 (B.driftAt q x)) := by
    refine (hu.const_mul _).add (tendsto_integral_of_dominated_convergence
      (fun z => (D z).toReal)
      (fun n => (B.correction_integrable q (u n)).aestronglyMeasurable)
      (integrable_toReal_of_lintegral_ne_top md.aemeasurable hD) ?_ ?_)
    · intro n
      filter_upwards [ae_lt_top md hD] with z hz
      have hn : ‖u n‖ₑ ≤ ‖b‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hb n)
      have hv : ‖χ (u n * K z) - u n * χ (K z)‖ₑ ≤ D z :=
        (drift_correction_le _ _).trans
          (add_le_add (mul_le_mul' hn (cut_mono (hb n) (K z))) le_rfl)
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hz.ne hv
    · exact ae_of_all _ fun z => (hc (K z)).sub (hu.mul_const _)
  have hj : Tendsto (fun n => B.jumpRate q (u n)) atTop (𝓝 (B.jumpRate q x)) := by
    refine tendsto_lintegral_of_dominated_convergence _ (fun n => hp (u n))
      (fun n => ae_of_all _ fun z => cut_mono (hb n) (K z))
      (B.jumpRate_finite q b) (ae_of_all _ fun z => ?_)
    exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min (hu.mul_const (K z)).eNorm).ennrpow_const 2
  exact (hd.eNorm.add hj).add ((hu.const_mul (B.σ q)).eNorm.ennrpow_const 2)

/-- Inward approximations include jumps of size exactly one in the limit. -/
theorem rate_inward (B : ξ.KernelModel) (q : ST d × Ω)
    (hb : ∀ n, |u n| ≤ |x|) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => B.rate q (u n)) atTop (𝓝 (B.rate q x)) := by
  refine B.rate_limit q hb hu fun z => ?_
  by_cases h : |x*z| ≤ 1
  · rw [show χ (x*z) = x*z from ite_eq_left h]
    apply (hu.mul_const z).congr'
    exact Eventually.of_forall fun n => Eq.symm (ite_eq_left (show |u n * z| ≤ 1 from by
      rw [abs_mul] at h ⊢
      exact (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg z)).trans h))
  rw [show χ (x*z) = 0 from ite_eq_right h]
  exact tendsto_const_nhds.congr'
    (((hu.mul_const z).abs.eventually (lt_mem_nhds (lt_of_not_ge h))).mono fun _ hn =>
      (ite_eq_right (not_le.mpr hn)).symm)

theorem rate_at_zero (B : ξ.KernelModel) (q : ST d × Ω)
    (hb : ∀ n, |u n| ≤ |b|) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => B.rate q (u n)) atTop (𝓝 0) := by
  rw [← B.rate_zero q]
  refine B.rate_limit q hb hu fun z => ?_
  have h : |0*z| ≤ 1 := by simp
  rw [show χ (0*z) = 0*z from ite_eq_left h]
  exact (hu.mul_const z).congr'
    (((hu.mul_const z).abs.eventually (gt_mem_nhds (by simp : |0*z| < 1))).mono fun _ hn =>
      (ite_eq_left hn.le).symm)

variable {F : ℕ → Field d Ω}

theorem Admissible.dominated (ha : B.Admissible H)
    (hf : ∀ n, ξ.Predictable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => B.mass (F n) ω) atTop (𝓝 0) := by
  filter_upwards [ha] with ω hω
  have hd : (∫⁻ y, 5 * B.rate (y,ω) (H (y,ω)) ∂base d) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (by norm_num : (5:ℝ≥0∞) ≠ ∞)]
    exact ENNReal.mul_ne_top (by norm_num) hω
  suffices h : Tendsto (fun n => B.mass (F n) ω) atTop (𝓝 (∫⁻ _ : ST d, (0:ℝ≥0∞) ∂base d)) by
    simpa using h
  refine tendsto_lintegral_of_dominated_convergence _ (fun n =>
    (B.rate_meas (hf n)).comp measurable_prodMk_right)
    (fun n => ae_of_all _ fun y => B.rate_mono _ (hb n (y,ω))) hd ?_
  exact ae_of_all _ fun y => B.rate_at_zero _ (fun n => hb n (y,ω)) (ht (y,ω))

theorem Admissible.cap_limit (ha : B.Admissible H)
    (hf : ∀ n, ξ.Predictable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => B.cap (F n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  suffices h : Tendsto (fun n => B.cap (F n)) atTop (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) by
    simpa using h
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.min (B.mass_meas (hf n)))
    (fun n => ae_of_all _ fun ω => min_le_left _ _) (by simp) ?_
  filter_upwards [ha.dominated hf hb ht] with ω h
  simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min h

theorem cap_fatou (B : ξ.KernelModel) (hf : ∀ n, ξ.Predictable (F n))
    (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    B.cap H ≤ liminf (fun n => B.cap (F n)) atTop := by
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (μ := P) (u := atTop)
    (fun n => measurable_const.min (B.mass_meas (hf n))))
  intro ω
  have hm (n) : Measurable (fun y => B.rate (y,ω) (F n (y,ω))) :=
    (B.rate_meas (hf n)).comp measurable_prodMk_right
  have hu : B.mass H ω ≤ liminf (fun n => B.mass (F n) ω) atTop :=
    (lintegral_mono fun y => (B.rate_inward (y,ω) (fun n => hb n (y,ω))
      (ht (y,ω))).liminf_eq.ge).trans (lintegral_liminf_le hm)
  exact (min_le_min le_rfl hu).trans_eq (inf_liminf (1:ℝ≥0∞))

end KernelModel
end LevyIntegration.Noise
