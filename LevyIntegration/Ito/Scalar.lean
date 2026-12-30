module

public import LevyIntegration.Ito.Square
public import LevyIntegration.Ito.JumpRemainder
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Scalar Itô formula simultaneously for every time -/

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration

namespace Ito
variable {f : ℝ → ℝ} {B : ℝ}

/-- Extend a cumulative jump identity from positive dense times to all
times by right continuity and absolute convergence at larger times. -/
theorem hasSum_of_dense {g : ℝ → ℝ≥0 → ℝ} {F : ℝ≥0 → ℝ}
    (hr : IsRightContinuous F)
    (hzero : ∀ s t, s ∉ Ioc 0 (t:ℝ≥0).toReal → g s t = 0)
    (hstable : ∀ s t u, s ∈ Ioc 0 (t:ℝ≥0).toReal → t ≤ u → g s t = g s u)
    (hd : ∀ j, 0 < denseSeq ℝ≥0 j →
      HasSum (fun s => g s (denseSeq ℝ≥0 j)) (F (denseSeq ℝ≥0 j))) (t : ℝ≥0) :
    HasSum (fun s => g s t) (F t) := by
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between
    (show t < t + 1 from lt_add_one _)
  let b := denseSeq ℝ≥0 j
  have hb : t < b := hj.1
  have hs := (hd j ((show 0 ≤ t from bot_le).trans_lt hb)).summable.norm
  have hbound (u) (hu : u ≤ b) (s) : ‖g s u‖ ≤ ‖g s b‖ := by
    by_cases h : s ∈ Ioc 0 (u:ℝ)
    · rw [hstable s u b h hu]
    · rw [hzero s u h, norm_zero]
      exact norm_nonneg _
  have hlim : Tendsto (fun u => ∑' s, g s u) (𝓝[>] t) (𝓝 (∑' s, g s t)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun s => ?_) ?_
    · apply tendsto_const_nhds.congr'
      by_cases h : s ≤ (t:ℝ)
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have he : t ≤ u := (show t < u from hu).le
        by_cases hp : 0 < s
        · exact hstable s t u ⟨hp,h⟩ he
        · rw [hzero s t (fun h' => hp h'.1), hzero s u (fun h' => hp h'.1)]
      · have he : ∀ᶠ u : ℝ≥0 in 𝓝[>] t, (u:ℝ) < s :=
          NNReal.continuous_coe.continuousWithinAt.eventually (gt_mem_nhds (lt_of_not_ge h))
        filter_upwards [he] with u hu
        rw [hzero s t (fun h' => h h'.2), hzero s u (fun h' => not_le.mpr hu h'.2)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with u hu
      exact hbound u (show u < b from hu).le
  have heq : (∑' s, g s t) = F t := by
    apply tendsto_nhds_unique_of_frequently_eq hlim (hr t).tendsto
    apply frequently_iff.mpr
    intro U hU
    obtain ⟨r,hr',hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r from hr')
    exact ⟨_,hsub hi,(hd i ((show 0 ≤ t from bot_le).trans_lt hi.1)).tsum_eq⟩
  rw [← heq]
  exact (Summable.of_norm_bounded hs (hbound t hb.le)).hasSum

def scalarTest (T : ℝ) (hf : ContDiff ℝ 2 f) (hb : ∀ x, ‖deriv f x‖ ≤ B) :
    WindowItoTest T where
  v _ := f
  vx _ := deriv f
  vs _ _ := 0
  meas_v := hf.continuous.measurable.comp measurable_snd
  meas_vx := (hf.continuous_deriv (by norm_num)).measurable.comp measurable_snd
  meas_vs := measurable_const
  cont_vx := ((hf.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn
  cont_vs _ _ := continuous_const
  deriv_x _ _ x := (hf.differentiable (by norm_num) x).hasDerivAt
  time_increment := by intros; simp
  bound := B
  bound_nonneg := (norm_nonneg _).trans (hb 0)
  bound_vx _ _ := hb
  bound_vs _ _ _ := by rw [norm_zero]; exact (norm_nonneg _).trans (hb 0)

theorem scalarTest_quadratic (T : ℝ) (hf : ContDiff ℝ 2 f) (hb : ∀ x, ‖deriv f x‖ ≤ B) :
    (scalarTest T hf hb).LocallyQuadratic := by
  intro A
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (hd.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun s hs x y hx hy => ?_⟩
  rw [WindowItoTest.remainder,ite_eq_left hs]
  exact remainder_bound hf (le_max_right _ _) (fun z hz => (hC z hz).trans (le_max_left _ _))
    (abs_le.mp hx) (abs_le.mp hy)

end Ito

namespace Noise
open Ito
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M I : ℝ≥0 → Ω → ℝ} {B : ℝ} {f : ℝ → ℝ}

def itoGradient (f : ℝ → ℝ) (M : ℝ≥0 → Ω → ℝ) (R : MarkField d Ω) : MarkField d Ω :=
  fun ω a => deriv f (leftMark d M ω a) * R ω a

theorem RealPredictable.itoGradient (hR : ξ.RealPredictable R) (ha : Adapted ξ.F M)
    (hf : ContDiff ℝ 2 f) : ξ.RealPredictable (Noise.itoGradient f M R) := by
  have hl := (leftMark_predictable ha).realtest (hf.continuous_deriv (by norm_num)).measurable
  exact ⟨hl.measurable.mul hR.measurable,hl.predictable.mul hR.predictable⟩

theorem itoGradient_second (M : ℝ≥0 → Ω → ℝ)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hb : ∀ x, ‖deriv f x‖ ≤ B) :
    (∫⁻ ω, ∫⁻ a, ‖itoGradient f M R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  refine mark_moment_mono (by norm_num) (ENNReal.ofReal_ne_top (r := B)) h2 ?_
  intro ω a
  rw [itoGradient, eNorm_mul, ← ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hb _)) le_rfl

/-- Scalar Itô formula as a process identity. A single exceptional set suffices
for every time, including zero. Only the first derivative needs a global bound. -/
theorem RealPredictable.ito_scalar (hR : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => M t ω))
    (hf : ContDiff ℝ 2 f) (hb : ∀ x, ‖deriv f x‖ ≤ B)
    (hI : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t (Noise.itoGradient f M R)) (I t))
    (hrI : ∀ᵐ ω ∂P, IsRightContinuous (fun t => I t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : ℝ => jumpRemainder f (Function.leftLim (fun r => M r ω) s.toNNReal)
        (pathJump (fun r => M r ω) t s)) (f (M t ω) - f (M 0 ω) - I t ω) := by
  have hd (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 < t →
      HasSum (fun s : ℝ => jumpRemainder f (Function.leftLim (fun r => M r ω) s.toNNReal)
        (pathJump (fun r => M r ω) t s)) (f (M t ω) - f (M 0 ω) - I t ω) := by
    by_cases ht : 0 < t
    · let V := scalarTest t hf hb
      have he : V.linear M R = Noise.markUpTo t (Noise.itoGradient f M R) := by
        funext ω a
        simp only [WindowItoTest.linear,WindowItoTest.weight,Noise.markUpTo,
          indicator,mem_preimage,Noise.itoGradient,V,scalarTest]
        split <;> simp
      have hi : ξ.CompensatedL2 (V.linear M R) (I t) := he.symm ▸ hI t
      filter_upwards [hR.ito_L2 h2 hM ha hr (show 0 < (t:ℝ) from ht) V
        (scalarTest_quadratic _ hf hb) hi] with ω h
      intro _
      simp only [V,scalarTest,Real.toNNReal_coe,integral_zero,sub_zero] at h
      apply h.congr_fun
      intro s
      by_cases hs : s ∈ Ioc 0 (t:ℝ)
      · rw [WindowItoTest.remainder,ite_eq_left hs]
        rfl
      · simp [WindowItoTest.remainder,jumpRemainder,pathJump,hs]
    · exact ae_of_all _ fun _ h => (ht h).elim
  filter_upwards [hr,hrI,ae_all_iff.mpr fun j => hd (denseSeq ℝ≥0 j)] with ω hm hi he
  apply hasSum_of_dense _ _ _ he
  · intro t
    exact (((hf.continuous.continuousAt.tendsto.comp (hm t).tendsto).sub_const _).sub
      (hi t).tendsto)
  · intro s t hs
    simp [jumpRemainder,pathJump,hs]
  · intro s t u hs htu
    have hu : s ∈ Ioc 0 (u:ℝ) := ⟨hs.1,hs.2.trans (NNReal.coe_le_coe.mpr htu)⟩
    simp only [pathJump,ite_eq_left hs,ite_eq_left hu]

end Noise
end LevyIntegration
