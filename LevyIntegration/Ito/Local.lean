module

public import LevyIntegration.Ito.Scalar
public import LevyIntegration.Process.MarkedLocal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section

/-! # Itô formula for arbitrary scalar C² functions

Localize the test in space. A càdlàg path on a compact time interval
stays in the region where all sufficiently large cutoffs agree, including
at both endpoints of every jump.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration

namespace Ito

private theorem cutoff_exists {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (n : ℕ) :
    ∃ (g : ℝ → ℝ) (B : ℝ), ContDiff ℝ 2 g ∧ (∀ x, ‖deriv g x‖ ≤ B) ∧
      ∀ x : ℝ, ‖x‖ ≤ n → g x = f x ∧ deriv g x = deriv f x := by
  let φ : ContDiffBump (0:ℝ) := ⟨n+1,n+2,by positivity,by linarith⟩
  let g := (φ : ℝ → ℝ) * f
  have hg : ContDiff ℝ 2 g := φ.contDiff.mul hf
  have hc : HasCompactSupport g := φ.hasCompactSupport.mul_right
  obtain ⟨B,hB⟩ := hc.deriv.exists_bound_of_continuous (hg.continuous_deriv (by norm_num))
  refine ⟨g,B,hg,hB,fun x hx => ?_⟩
  have h : x ∈ Metric.ball (0:ℝ) φ.rIn := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.trans_lt (lt_add_one _)
  have he : g =ᶠ[𝓝 x] f := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball h] with y hy
    change φ y = 1 at hy
    simp [g,hy]
  exact ⟨he.self_of_nhds,he.deriv_eq⟩

/-- The change in the test function after subtracting the nonlinear jump sum. -/
def linearPart (f : ℝ → ℝ) (X : ℝ≥0 → ℝ) (t : ℝ≥0) :=
  f (X t) - f (X 0) - ∑' s : ℝ, jumpRemainder f (Function.leftLim X s.toNNReal)
    (pathJump X t s)

private theorem local_identity {X Y : ℝ≥0 → ℝ} {f g : ℝ → ℝ} {b : ℝ≥0} {A : ℝ}
    (hc : IsCadlag X) (hb : ∀ t ≤ b, ‖X t‖ ≤ A)
    (hg : ∀ x, ‖x‖ ≤ A → g x = f x ∧ deriv g x = deriv f x)
    (he : ∀ t, HasSum (fun s : ℝ => jumpRemainder g (Function.leftLim X s.toNNReal)
      (pathJump X t s)) (g (X t) - g (X 0) - Y t)) :
    (∀ t, 0 < t → t ≤ b → deriv g (Function.leftLim X t) = deriv f (Function.leftLim X t)) ∧
    ∀ t ≤ b, HasSum (fun s : ℝ => jumpRemainder f (Function.leftLim X s.toNNReal)
      (pathJump X t s)) (f (X t) - f (X 0) - Y t) := by
  have hl (t) (ht : 0 < t) (hu : t ≤ b) : ‖Function.leftLim X t‖ ≤ A := by
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    apply le_of_tendsto (hc.tendsto_nhdsLT_leftLim t).norm
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hb s ((show s < t from hs).le.trans hu)
  refine ⟨fun t ht hu => (hg _ (hl t ht hu)).2,fun t ht => ?_⟩
  have h := he t
  rw [(hg _ (hb t ht)).1,(hg _ (hb 0 bot_le)).1] at h
  apply h.congr_fun
  intro s
  by_cases hs : s ∈ Ioc 0 (t:ℝ)
  · have hu := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
    have hh := hg _ (hl _ (Real.toNNReal_pos.mpr hs.1) hu)
    simp only [jumpRemainder,pathJump,ite_eq_left hs,add_sub_cancel,hh.1,hh.2,
      (hg _ (hb _ hu)).1]
  · simp [jumpRemainder,pathJump,hs]

end Ito

namespace Noise
open Ito
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}

set_option maxHeartbeats 500000 in
/-- Itô's formula without growth assumptions on the scalar C² test. The
linear term is the unique local integral of the predictable gradient. -/
theorem RealPredictable.ito_C2 (hR : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω))
    (hf : ContDiff ℝ 2 f) :
    ∃ I, ξ.IsLocalMarkedIntegral (Noise.itoGradient f M R) I ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        HasSum (fun s : ℝ => jumpRemainder f (Function.leftLim (fun r => M r ω) s.toNNReal)
          (pathJump (fun r => M r ω) t s)) (f (M t ω) - f (M 0 ω) - I t ω) := by
  choose g B hg hb he using cutoff_exists hf
  let U := fun n => Noise.itoGradient (g n) M R
  have hp : ∀ n, ξ.RealPredictable (U n) := fun n => hR.itoGradient ha (hg n)
  have hq n := itoGradient_second M h2 (hb n)
  choose Y hy hay hpath _ using fun n => (hp n).exists_marked_process (hq n)
  have hcy n : ∀ᵐ ω ∂P, IsCadlag (fun t => Y n t ω) :=
    (hpath n).mono fun _ h => h.2.1
  have hit n := hR.ito_scalar h2 hM ha (hc.mono fun _ h => h.isRightContinuous)
    (hg n) (hb n) (hy n) ((hcy n).mono fun _ h => h.isRightContinuous)
  let I := fun t ω => linearPart f (fun r => M r ω) t
  have hl : ∀ᵐ ω ∂P, ∀ b : ℝ≥0, ∀ᶠ n in atTop,
      (∀ a, markTime a ∈ Ioc 0 (b:ℝ) → U n ω a = Noise.itoGradient f M R ω a) ∧
      ∀ t ≤ b, HasSum (fun s : ℝ => jumpRemainder f (Function.leftLim (fun r => M r ω) s.toNNReal)
        (pathJump (fun r => M r ω) t s)) (f (M t ω) - f (M 0 ω) - Y n t ω) := by
    filter_upwards [hc,ae_all_iff.mpr hit] with ω h hω
    intro b
    obtain ⟨A,hA⟩ := (isBounded_image_of_isCadlag_of_isCompact h
      (isCompact_Icc (a := 0) (b := b))).exists_norm_le
    obtain ⟨N,hN⟩ := exists_nat_gt A
    filter_upwards [eventually_ge_atTop N] with n hn
    have hbound (t) (ht : t ≤ b) : ‖M t ω‖ ≤ (n:ℝ) :=
      (hA _ ⟨t,⟨bot_le,ht⟩,rfl⟩).trans (hN.le.trans (Nat.cast_le.mpr hn))
    obtain ⟨hd,hs⟩ := local_identity (Y := fun t => Y n t ω) h hbound (he n) (hω n)
    refine ⟨fun a hm => ?_,hs⟩
    have ht := Real.toNNReal_pos.mpr hm.1
    simp only [U,Noise.itoGradient,leftMark,leftEval_eq_leftLim h ht,
      hd _ ht (Real.toNNReal_le_iff_le_coe.mpr hm.2)]
  have eq (ω) (t) (n) (hs : HasSum (fun s : ℝ => jumpRemainder f
      (Function.leftLim (fun r => M r ω) s.toNNReal) (pathJump (fun r => M r ω) t s))
      (f (M t ω) - f (M 0 ω) - Y n t ω)) : Y n t ω = I t ω := by
    simp only [I,linearPart,hs.tsum_eq,sub_sub_cancel]
  refine ⟨I,IsLocalMarkedIntegral.of_eventually (hR.itoGradient ha hf) hp hq hy hay hcy ?_,?_⟩
  · exact hl.mono fun ω h b => (h b).mono fun n hn =>
      ⟨hn.1,fun t ht => eq ω t n (hn.2 t ht)⟩
  · filter_upwards [hl] with ω h
    intro t
    obtain ⟨n,_,hn⟩ := (h t).exists
    rw [← eq ω t n (hn t le_rfl)]
    exact hn t le_rfl

end Noise
end LevyIntegration
