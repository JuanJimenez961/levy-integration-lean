module

public import LevyIntegration.Process.MarkedMartingale
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # The jump remainder in the scalar Itô formula

The analytic part is independent of the noise model. On compact intervals
a càdlàg path and its left limits are bounded. Hence local C² bounds
suffice whenever the jumps have summable squares.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration

namespace Ito

def jumpRemainder (f : ℝ → ℝ) (x u : ℝ) :=
  f (x + u) - f x - deriv f x * u

/-- On a compact interval the second derivative controls the nonlinear part. -/
theorem remainder_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {B C x y : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z ∈ Icc (-B) B, ‖deriv (deriv f) z‖ ≤ C)
    (hx : x ∈ Icc (-B) B) (hy : y ∈ Icc (-B) B) :
    ‖jumpRemainder f x (y - x)‖ ≤ C * (y - x) ^ 2 := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  let g := fun z => f z - deriv f x * z
  have hg (z : ℝ) : HasDerivAt g (deriv f z - deriv f x) z := by
    have he := (hf.differentiable (by norm_num) z).hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul (deriv f x))
    rw [mul_one] at he
    exact he
  have he (z : ℝ) (hz : z ∈ uIcc x y) : ‖deriv f z - deriv f x‖ ≤ C * ‖y-x‖ := by
    refine ((convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun w _ => hd.differentiable (by norm_num) w) hb hx (uIcc_subset_Icc hx hy hz)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment (by rwa [segment_eq_uIcc])) hc
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hg z).hasDerivWithinAt) he left_mem_uIcc right_mem_uIcc
  rw [show jumpRemainder f x (y - x) = g y - g x by
    simp only [jumpRemainder, g, add_sub_cancel]
    ring]
  simpa only [mul_assoc, ← sq, Real.norm_eq_abs, sq_abs] using h

/-- Absolute convergence of the Jacod–Shiryaev jump correction for any
scalar càdlàg path with square-summable jumps on the interval. -/
theorem summable_jumpRemainder {M : ℝ≥0 → ℝ} (hm : IsCadlag M)
    {t : ℝ≥0} (hs : Summable (fun s => pathJump M t s ^ 2))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Summable (fun s : ℝ => ‖jumpRemainder f (Function.leftLim M s.toNNReal)
      (pathJump M t s)‖) := by
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hm
    (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  have hb (s : ℝ≥0) (hs : s ≤ t) : ‖M s‖ ≤ B :=
    hB _ ⟨s,⟨bot_le,hs⟩,rfl⟩
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    (hd.continuous_deriv le_rfl).continuousOn
  apply (hs.mul_left (max C 0)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro s
  by_cases h : s ∈ Ioc 0 (t:ℝ)
  · have ht := Real.toNNReal_le_iff_le_coe.mpr h.2
    let _ : (𝓝[<] s.toNNReal).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0,Real.toNNReal_pos.mpr h.1⟩
    have hl : ‖Function.leftLim M s.toNNReal‖ ≤ B := by
      apply le_of_tendsto (hm.tendsto_nhdsLT_leftLim s.toNNReal).norm
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hb r ((show r < s.toNNReal from hr).le.trans ht)
    rw [pathJump, ite_eq_left h]
    exact remainder_bound hf (le_max_right _ _) (fun z hz => (hC z hz).trans (le_max_left _ _))
      (abs_le.mp hl) (abs_le.mp (hb _ ht))
  · simp only [pathJump, ite_eq_right h, jumpRemainder, add_zero, sub_self, mul_zero,
      norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

end Ito

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω}

/-- The quadratic jump sum is the raw sample integral of squared marks.
In particular, every scalar C² correction converges absolutely on this
same event, for every finite horizon. -/
theorem Noise.RealPredictable.exists_ito_jumps (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) ∧
      Martingale M ξ.F P ∧ ∀ᵐ ω ∂P,
        let X := fun t => M t ω
        IsCadlag X ∧ ∀ t : ℝ≥0,
          HasSum (fun s => pathJump X t s ^ 2) (rawPath (ξ.N ω) (fun a => R ω a ^ 2) t) ∧
          ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
            Summable (fun s : ℝ => ‖Ito.jumpRemainder f (Function.leftLim X s.toNNReal)
              (pathJump X t s)‖) := by
  obtain ⟨M,hM,ha,hpath,-⟩ := hR.exists_marked_process hf
  have hi : ∀ᵐ ω ∂P, Integrable (fun a => R ω a ^ 2) (ξ.N ω) := by
    apply (hR.realtest (f := fun x => x ^ 2) (by fun_prop)).integrable_sample
    simpa only [eNorm_pow, ENNReal.rpow_two] using hf
  refine ⟨M,hM,hR.marked_martingale hf hM ha,?_⟩
  filter_upwards [hpath,hi,ξ.ae_simpleSample] with ω hm hω hs
  intro X
  refine ⟨hm.2.1,fun t => ?_⟩
  have hsq : HasSum (fun s => pathJump X t s ^ 2)
      (rawPath (ξ.N ω) (fun a => R ω a ^ 2) t) := by
    let S := markTime (d := d) ⁻¹' Ioc 0 (t:ℝ)
    have hS : MeasurableSet S := measurable_markTime measurableSet_Ioc
    have he : (fun a => (S.indicator (R ω) a) ^ 2) =
        S.indicator (fun a => R ω a ^ 2) := by
      funext a
      by_cases ha : a ∈ S <;> simp [ha]
    have hq : Integrable (fun a => (S.indicator (R ω) a) ^ 2) (ξ.N ω) :=
      he.symm ▸ hω.indicator hS
    have h := hs.hasSum_slices (S.indicator (R ω)) (fun _ u => u ^ 2) (by simp) hq
    rw [he, integral_indicator hS] at h
    exact h.congr_fun fun s => congrArg (fun u => u ^ 2) (pathJump_eq _ hm.2.2 t s)
  exact ⟨hsq, fun _ h => Ito.summable_jumpRemainder hm.2.1 hsq.summable h⟩

end LevyIntegration
