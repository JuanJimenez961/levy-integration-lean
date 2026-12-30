module

public import LevyIntegration.Quadratic.Martingale
public import LevyIntegration.Process.JumpSquare
public import LevyIntegration.Process.MarkedKernel

@[expose] public section

/-! # Mean-square control of all grid increments of the omitted jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R : MarkField d Ω}

/-- The compensated integral of a retained mark is the elementary centered sum. -/
theorem RealPredictable.compensated_cutoff (hp : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (j : ℕ) (t : ℝ≥0) :
    ξ.CompensatedL2 (Noise.markUpTo t (retain R j)) (ξ.markCutoff R j t) := by
  have hm := (hp.truncate j).markUpTo t
  have h1 : (∫⁻ ω, ∫⁻ a, ‖Noise.markUpTo t (retain R j) ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
    rw [markUpTo_retain]
    exact retain_first_finite (by norm_num : (1:ℝ) ≤ 2) j (markUpTo_second t h2)
  have hf := markUpTo_second (R := retain R j) t
    (ne_top_of_le_ne_top h2 (lintegral_mono fun ω => lintegral_mono fun a =>
      ENNReal.rpow_le_rpow (above_le j (R ω a)) (by norm_num)))
  obtain ⟨I,hi⟩ := exists_compensated hm hf
  exact hi.congr_right (hi.eq_centered hm h1)

theorem RealPredictable.cutoff_martingale (hp : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (j : ℕ) : Martingale (ξ.markCutoff R j) ξ.F P := by
  have hf : (∫⁻ ω, ∫⁻ a, ‖retain R j ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top h2 (lintegral_mono fun ω => lintegral_mono fun a =>
      ENNReal.rpow_le_rpow (above_le j (R ω a)) (by norm_num))
  have hi := (hp.truncate j).integrable_sample
    (retain_first_finite (by norm_num : (1:ℝ) ≤ 2) j h2)
  exact (hp.truncate j).marked_martingale hf (hp.compensated_cutoff h2 j)
    ((hp.truncate j).centered_adapted hi)

theorem RealPredictable.cutoff_error (hp : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hx : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (X t)) (t : ℝ≥0) :
    Tendsto (fun j => eLpNorm (X t - ξ.markCutoff R j t) 2 P) atTop (𝓝 0) := by
  have hl := (hx t).square_limit (hp.markUpTo t) (markUpTo_second t h2)
  have he (j) : eLpNorm (X t - ξ.markCutoff R j t) 2 P =
      (∫⁻ ω, ‖ξ.centered (retain (Noise.markUpTo t R) j) ω - X t ω‖ₑ ^ (2:ℝ) ∂P) ^ (1/2:ℝ) := by
    rw [eLpNorm_sub_comm]
    have hm := (hp.compensated_cutoff h2 j t).1.sub (hx t).1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hm.aestronglyMeasurable,ENNReal.toReal_ofNat,markCutoff,markUpTo_retain]
    rfl
  simp_rw [he]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
    using hl.ennrpow_const (1/2:ℝ)

theorem RealPredictable.qsum_cutoff_error (hp : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hx : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (X t)) (hm : Martingale X ξ.F P)
    (hT : 0 < T) (k : ℕ → ℕ) :
    TendstoInMeasure P (fun j ω =>
      qsum T (realPath (X - ξ.markCutoff R j) ω) (k j) (k j+1)) atTop (fun _ => 0) := by
  let _ := ξ.isProbability
  exact qsum_small_martingale hT (fun j => hm.sub (hp.cutoff_martingale h2 j))
    (fun j t => (hx t).memLp_two.sub (hp.compensated_cutoff h2 j t).memLp_two)
    (hp.cutoff_error h2 hx T.toNNReal) k

end LevyIntegration.Noise
