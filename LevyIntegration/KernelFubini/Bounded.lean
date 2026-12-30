module

public import LevyIntegration.KernelFubini.Truncation

@[expose] public section

/-! # Bounded multipliers without first moments of the large jumps -/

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
variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α} {V : α → Field d Ω}

theorem admissible_one (B : ξ.KernelModel) :
    B.Admissible 1 ↔
      (∀ᵐ ω ∂P, Integrable (fun y => B.b (y,ω)) (base d)) ∧
      (∀ᵐ ω ∂P, ξ.markMass cutSquare B.K ω ≠ ∞) ∧
      (∀ᵐ ω ∂P, pathEnergy B.σ ω ≠ ∞) := by
  have hp : ξ.Predictable 1 := ⟨measurable_const,measurable_const⟩
  have hs : scaleMark 1 B.K = B.K := by funext ω a; simp [scaleMark]
  rw [B.admissible_iff hp,hs,mul_one]
  simp [drift,driftAt]

theorem Admissible.bounded (ha : B.Admissible 1) {c : ℝ} (hb : ∀ q, |H q| ≤ |c|) :
    B.Admissible H := by
  let L := 1 + ‖c‖ₑ
  have ht : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  filter_upwards [ha] with ω hω
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (scaleBound_finite ht) hω) ?_
  unfold mass
  rw [← lintegral_const_mul' _ _ (scaleBound_finite ht)]
  refine lintegral_mono fun y => ?_
  have h : ‖H (y,ω)‖ₑ ≤ ‖c‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hb _)
  simpa only [Pi.one_apply,mul_one] using B.rate_scale (y,ω) le_self_add ht (h.trans le_add_self) 1

theorem bounded_correction (hp : ξ.Predictable H) {c : ℝ} (hb : ∀ q, |H q| ≤ |c|)
    (ha : B.Admissible 1) :
    ∀ᵐ ω ∂P, Integrable ((clipped (scaleMark H B.K)-scaleMark H (clipped B.K)) ω) ξ.intensity := by
  have hm := (B.mark_pred.scaleMark hp).clipped.difference (B.mark_pred.clipped.scaleMark hp)
  filter_upwards [((B.admissible_iff hp).mp (ha.bounded hb)).2.1,
    ((B.admissible_one).mp ha).2.1] with ω h₁ h₂
  refine ⟨(hm.path ω).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def,lt_top_iff_ne_top]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (show ‖c‖ₑ ≠ ∞ from eNorm_ne_top) h₁,h₂⟩) ?_
  unfold markMass
  rw [← lintegral_const_mul' _ _ eNorm_ne_top,
    ← lintegral_add_right _ (show Measurable (fun a : ST d × ℝ => cutSquare (B.K ω a)) from
      cutSquare_meas.comp (B.mark_pred.path ω))]
  refine lintegral_mono fun a => (drift_correction_le (H (a.1,ω)) (B.K ω a)).trans
    (add_le_add (mul_le_mul' ?_ le_rfl) le_rfl)
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hb _)

theorem integral_of_bounded (hp : ξ.Predictable H) {c : ℝ} (hb : ∀ q, |H q| ≤ |c|)
    (ha : B.Admissible 1) (hi : ξ.LocalCompensated (scaleMark H (clipped B.K)) I)
    (hg : B.W.LocalIntegral (B.σ * H) J) :
    B.IsIntegral H (fun ω => (∫ y, B.b (y,ω) * H (y,ω) ∂base d) +
      (∫ a, scaleMark H (retain B.K 0) ω a ∂ξ.N ω) + I ω + J ω) := by
  have hd : ∀ᵐ ω ∂P, Integrable (fun y => B.adjusted (clipped B.K) (y,ω) * H (y,ω)) (base d) := by
    rw [adjusted_clipped]
    filter_upwards [((B.admissible_one).mp ha).1] with ω hω
    refine (hω.abs.mul_const |c|).mono'
      (((B.drift_pred.mul hp).measurable.comp measurable_prodMk_right).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have he : B.K - clipped B.K = retain B.K 0 := sub_eq_iff_eq_add.mpr (clipped_split B.K).symm
  simpa only [adjusted_clipped,he] using B.canonical_truncation.integral_of_correction hp hi
    (((B.admissible_iff hp).mp (ha.bounded hb)).2.1) (bounded_correction hp hb ha) hd hg

end KernelModel
end LevyIntegration.Noise
