module

public import LevyIntegration.Marked.Clock
import all LevyIntegration.ReverseCompensation
import all LevyIntegration.Approximants
import all LevyIntegration.Process.JumpSquare

@[expose] public section

/-! # Pathwise compensation and the actual sums of squared marks -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

def markSquare (x : ℝ) := ‖x‖ₑ ^ (2:ℝ)
def cutSquare (x : ℝ) := (min 1 ‖x‖ₑ) ^ (2:ℝ)

theorem markSquare_meas : Measurable markSquare := measurable_id.eNorm.pow_const _
theorem cutSquare_meas : Measurable cutSquare :=
  (measurable_const.min measurable_id.eNorm).pow_const _

@[simp] theorem markSquare_zero : markSquare 0 = 0 := by simp [markSquare]
@[simp] theorem cutSquare_zero : cutSquare 0 = 0 := by simp [cutSquare]

theorem RealPredictable.markClip_exact (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (hn : 0 < n) (hf : ξ.markMass w R ω ≠ ∞) :
    ξ.markMass w (ξ.markClip w R n) ω = min (↑n) (ξ.markMass w R ω) := by
  by_cases h : ξ.markMass w R ω ≤ n
  · rw [min_eq_right h]
    simp only [Noise.markMass,hr.markClip_eq hw h]
  refine le_antisymm (hr.markClip_le hw hz n ω) ?_
  rw [min_eq_left (le_of_not_ge h),hr.markClip_mass hw hz]
  rw [hr.mass_eq hw] at hf h
  exact (mass_fills_level hf hn (lt_of_not_ge h)).trans
    (lintegral_mono_set (fun y hy => le_of_lt (show past (ξ.markDensity w R) y.1 ω < n from hy)))

theorem RealPredictable.sample_finite (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (hf : ∀ᵐ ω ∂P, ξ.markMass w R ω ≠ ∞) :
    ∀ᵐ ω ∂P, (∫⁻ a, w (R ω a) ∂ξ.N ω) ≠ ∞ := by
  have hs (n : ℕ) : ∀ᵐ ω ∂P, (∫⁻ a, w (ξ.markClip w R n ω a) ∂ξ.N ω) < ∞ := by
    have hp := (hr.markClip hw hz n).test_enn hw
    apply ae_lt_top' hp.aemeasurable
    rw [ξ.compensation hp]
    exact hr.markClip_finite hw hz n
  filter_upwards [hf,ae_all_iff.mpr hs] with ω hω hi
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hω
  simpa only [hr.markClip_eq hw hn.le] using (hi n).ne

theorem RealPredictable.sample_integrable (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass (fun x => ‖x‖ₑ) R ω ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω) := by
  filter_upwards [hr.sample_finite measurable_id.eNorm (eNorm_zero) hf] with ω hω
  exact ⟨(hr.path ω).aestronglyMeasurable,by rw [hasFiniteIntegral_def]; exact lt_top_iff_ne_top.mpr hω⟩

theorem cutSquare_count {μ : Measure (Mark d)} {f : Mark d → ℝ}
    (hm : Measurable f) (hf : (∫⁻ a, cutSquare (f a) ∂μ) ≠ ∞) (n : ℕ) :
    μ {a | 1 / ((n : ℝ) + 1) < |f a|} ≠ ∞ := by
  have hc : ((n:ℝ≥0∞) + 1) ^ (2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hf) ?_
  rw [← lintegral_const_mul' _ _ hc,← setLIntegral_one,
    ← lintegral_indicator (show MeasurableSet {a | 1 / ((n : ℝ) + 1) < |f a|} from
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hm))]
  exact lintegral_mono fun _ => above_count_bound _ _

theorem RealPredictable.retained_integrable (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ j, Integrable (retain R j ω) (ξ.N ω) := by
  filter_upwards [hr.sample_finite cutSquare_meas cutSquare_zero hf,
    ξ.ae_null_of_lt_one] with ω hω hg
  exact retained_sum_integrable (hr.path ω) hg (cutSquare_count (hr.path ω) hω)

theorem RealPredictable.sample_square (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun a => R ω a ^ 2) (ξ.N ω) := by
  filter_upwards [hr.sample_finite cutSquare_meas cutSquare_zero hf,
    ξ.ae_null_of_lt_one] with ω hω hg
  obtain ⟨n,hn⟩ := bounded_of_finite_large_count (hr.path ω) hg
    (by simpa using cutSquare_count (hr.path ω) hω 0)
  refine ⟨((hr.path ω).pow_const (2:ℕ)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def,lt_top_iff_ne_top]
  have hc : ((n:ℝ≥0∞) + 1) ^ (2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hω) ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono_ae (hn.mono fun _ hx => square_bound hx)

end LevyIntegration.Noise
