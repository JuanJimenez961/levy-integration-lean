module

public import LevyIntegration.Process.MarkedKernel

@[expose] public section

/-! # Doléans–Dade correction for nonnegative marked kernels

The kernel can already incorporate a time restriction. Only the last
identity, which separates the raw sum and its compensator, requires L¹.
-/

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section

namespace LevyIntegration

def logGap (x : ℝ) := x - log (1 + x)

@[simp] theorem logGap_zero : logGap 0 = 0 := by simp [logGap]

theorem logGap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logGap x := by
  exact sub_nonneg.mpr (by linarith [log_le_sub_one_of_pos (show 0 < 1 + x by positivity)])

theorem logGap_le_half_sq {x : ℝ} (hx : 0 ≤ x) : logGap x ≤ x ^ 2 / 2 := by
  have h : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ x ^ 3 by positivity]
  exact sub_le_comm.mp (h.trans (le_log_one_add_of_nonneg hx))

theorem measurable_logGap : Measurable logGap :=
  measurable_id.sub (measurable_const.add measurable_id).log

namespace Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {q : Mark d → ℝ} {M : Ω → ℝ}

/-- The nonnegative sample correction J. -/
def ddCorrection (ξ : Noise d P) (q : Mark d → ℝ) (ω : Ω) :=
  ∫ a, logGap (q a) ∂ξ.N ω

/-- Compensated representation, with M a representative of the compensated integral. -/
def doleansDade (ξ : Noise d P) (q : Mark d → ℝ) (M : Ω → ℝ) (ω : Ω) :=
  exp (M ω - ξ.ddCorrection q ω)

theorem ddCorrection_bound (hq : Measurable q) (hn : ∀ a, 0 ≤ q a)
    (h₂ : MemLp q 2 ξ.intensity) :
    (∀ᵐ ω ∂P, Integrable (fun a => logGap (q a)) (ξ.N ω)) ∧
    Integrable (ξ.ddCorrection q) P ∧
    (∫ ω, ξ.ddCorrection q ω ∂P) ≤ (∫ a, q a ^ 2 ∂ξ.intensity) / 2 := by
  have hm := measurable_logGap.comp hq
  have hu := h₂.integrable_sq.div_const 2
  have hi : Integrable (fun a => logGap (q a)) ξ.intensity := by
    refine hu.mono' hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (logGap_nonneg (hn a))]
    exact logGap_le_half_sq (hn a)
  obtain ⟨hs,hj,he⟩ := kernel_sample hm hi
  exact ⟨hs, hj, he.trans_le ((integral_mono hi hu (fun a => logGap_le_half_sq (hn a))).trans_eq
    (integral_div _ _))⟩

theorem exists_doleansDade (hq : Measurable q) (hn : ∀ a, 0 ≤ q a)
    (h₂ : MemLp q 2 ξ.intensity) :
    ∃ M, ξ.CompensatedL2 (fun _ => q) M ∧ AEMeasurable (ξ.doleansDade q M) P ∧
      ∀ ω, 0 < ξ.doleansDade q M ω := by
  obtain ⟨I,hI⟩ := exists_compensated (ξ.kernel_predictable hq) (kernel_second h₂)
  exact ⟨I, hI, Real.continuous_exp.measurable.comp_aemeasurable
    (hI.1.sub (ddCorrection_bound hq hn h₂).2.1.aemeasurable), fun _ => exp_pos _⟩

theorem CompensatedL2.doleansDade_log (hM : ξ.CompensatedL2 (fun _ => q) M)
    (hq : Measurable q) (hn : ∀ a, 0 ≤ q a) (hi : Integrable q ξ.intensity) :
    ∀ᵐ ω ∂P, ξ.doleansDade q M ω =
      exp ((∫ a, log (1 + q a) ∂ξ.N ω) - ∫ a, q a ∂ξ.intensity) := by
  filter_upwards [hM.eq_centered_kernel hq hi, (kernel_sample hq hi).1] with ω he hs
  have hl : Integrable (fun a => log (1 + q a)) (ξ.N ω) := by
    refine hs.mono' (measurable_const.add hq).log.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith [hn a]))]
    exact sub_nonneg.mp (logGap_nonneg (hn a))
  unfold doleansDade ddCorrection logGap
  rw [he, centered, integral_sub hs hl]
  congr 1
  ring

end Noise
end LevyIntegration
