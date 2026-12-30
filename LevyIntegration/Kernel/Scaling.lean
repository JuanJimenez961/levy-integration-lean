module

public import LevyIntegration.Kernel.Bounds

@[expose] public section

/-! # Solidity of the characteristic domain -/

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

def scaleBound (L : ℝ≥0∞) := L + (L * L ^ 2 + 1) + L ^ 2 + L ^ 2

theorem scaleBound_finite {L : ℝ≥0∞} (h : L ≠ ∞) : scaleBound L ≠ ∞ := by
  have hu := ENNReal.pow_ne_top (n := 2) h
  simp [scaleBound,h,hu,ENNReal.mul_ne_top h hu]

theorem rate_scale (B : ξ.KernelModel) (q : ST d × Ω) {c : ℝ} {L : ℝ≥0∞}
    (hL : 1 ≤ L) (ht : L ≠ ∞) (hc : ‖c‖ₑ ≤ L) (x : ℝ) :
    B.rate q (c*x) ≤ scaleBound L * B.rate q x := by
  have hd : ‖B.driftAt q x‖ₑ ≤ B.rate q x := le_self_add.trans le_self_add
  have hj : B.jumpRate q x ≤ B.rate q x := le_add_self.trans le_self_add
  have hg : markSquare (B.σ q * x) ≤ B.rate q x := le_add_self
  have hu := (B.scaled_rate q x hL ht hc).trans (mul_le_mul' le_rfl hj)
  have he : (∫⁻ z, ‖χ (c * (x * B.K q.2 (q.1,z))) - c * χ (x * B.K q.2 (q.1,z))‖ₑ ∂ξ.ν) ≤
      ‖c‖ₑ * B.jumpRate q (c*x) + B.jumpRate q x := by
    have hm : Measurable (fun z => cutSquare (x * B.K q.2 (q.1,z))) :=
      cutSquare_meas.comp (measurable_const.mul (B.kernel_meas q))
    unfold jumpRate
    rw [← lintegral_const_mul' _ _ eNorm_ne_top,← lintegral_add_right _ hm]
    refine lintegral_mono fun z => ?_
    rw [mul_assoc c x]
    exact drift_correction_le _ _
  have hb : ‖B.driftAt q (c*x)‖ₑ ≤
      L * B.rate q x + (L * L ^ 2 + 1) * B.rate q x := by
    rw [B.driftAt_scale,add_mul,one_mul,mul_assoc]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [eNorm_mul]
      exact mul_le_mul' hc hd
    · exact (eNorm_integral_le_lintegral_eNorm _).trans (he.trans
        (add_le_add (mul_le_mul' hc hu) hj))
  rw [scaleBound,add_mul,add_mul,add_mul L]
  refine add_le_add (add_le_add hb hu) ?_
  rw [mul_left_comm,markSquare,eNorm_mul,ENNReal.rpow_two,mul_pow]
  exact mul_le_mul' (pow_le_pow_left' hc 2) (by simpa only [markSquare,ENNReal.rpow_two] using hg)

theorem rate_mono (B : ξ.KernelModel) (q : ST d × Ω) {x y : ℝ} (h : |y| ≤ |x|) :
    B.rate q y ≤ 5 * B.rate q x := by
  by_cases hx : x = 0
  · have hy : y = 0 := abs_nonpos_iff.mp (by simpa [hx] using h)
    simp [hy]
  have hc : ‖y/x‖ₑ ≤ 1 := (abs_iff_enorm _).mp (by
    rw [abs_div]; exact (div_le_one (abs_pos.mpr hx)).mpr h)
  simpa only [div_mul_cancel₀ _ hx,show scaleBound 1 = 5 by norm_num [scaleBound]]
    using B.rate_scale q le_rfl ENNReal.one_ne_top hc x

theorem mass_mono (B : ξ.KernelModel) (h : ∀ z, |G z| ≤ |H z|) (ω : Ω) :
    B.mass G ω ≤ 5 * B.mass H ω := by
  unfold mass
  rw [← lintegral_const_mul' _ _ (by norm_num : (5:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun _ => B.rate_mono _ (h _)

theorem Admissible.mono (ha : B.Admissible H) (h : ∀ z, |G z| ≤ |H z|) :
    B.Admissible G := Eventually.mono ha fun ω hu =>
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hu) (B.mass_mono h ω)

theorem Admissible.locally (ha : B.Admissible H) : B.LocallyAdmissible H :=
  fun _ => ha.mono (abs_indicator_le _ _)

theorem FiniteWindows.simple (hw : B.FiniteWindows) (hs : ξ.SimpleField H) : B.Admissible H := by
  obtain ⟨_,hr,D,hm,hf,hz⟩ := hs
  let L := 1 + hr.toFinset.sup (fun x => ‖x‖ₑ)
  have hL : (1:ℝ≥0∞) ≤ L := le_self_add
  have ht : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ne_of_lt
    ((Finset.sup_lt_iff bot_lt_top).mpr fun _ _ => eNorm_lt_top)⟩
  filter_upwards [hw D hm hf] with ω hω
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (scaleBound_finite ht) hω) ?_
  rw [← lintegral_indicator hm,← lintegral_const_mul' _ _ (scaleBound_finite ht)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ D
  · have h : ‖H (y,ω)‖ₑ ≤ L :=
      (Finset.le_sup (f := fun x => ‖x‖ₑ) (hr.mem_toFinset.mpr (mem_range_self (y,ω)))).trans
        le_add_self
    rw [indicator_of_mem hy]
    simpa only [mul_one] using B.rate_scale (y,ω) hL ht h 1
  simp [hy,hz (y,ω) hy]

end KernelModel
end LevyIntegration.Noise
