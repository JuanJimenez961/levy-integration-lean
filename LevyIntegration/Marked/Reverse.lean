module

public import LevyIntegration.Marked.Local

@[expose] public section

/-! # Quantitative reverse compensation for bounded nonnegative marks -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

private theorem tail_le (x y : ℝ) (hy : ‖y‖ₑ ≤ 1) :
    2 * ‖x‖ₑ ≤ 8 * min 1 ‖x‖ₑ + ‖x-y‖ₑ ^ (2:ℝ) := by
  have hb := (abs_iff_enorm _).mpr hy
  have h : 2 * |x| ≤ 8 * min 1 |x| + |x-y| ^ 2 := by
    rcases le_total |x| 1 with hx | hx
    · rw [min_eq_right hx]
      nlinarith [abs_nonneg x,sq_nonneg |x-y|]
    rw [min_eq_left hx]
    have ht : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
    nlinarith [sq_nonneg (|x-y|-1)]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_min,ENNReal.ofReal_one,
    ENNReal.ofReal_pow (abs_nonneg _),← Real.eNorm_eq_ofReal_abs,
    ← Real.eNorm_eq_ofReal_abs] at he
  norm_num at he ⊢
  exact he

theorem eNorm_integral_nonneg_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hp : ∀ a, 0 ≤ f a) :
    ‖∫ a, f a ∂μ‖ₑ = ∫⁻ a, ‖f a‖ₑ ∂μ := by
  rw [Real.eNorm_eq_ofReal (integral_nonneg hp),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hf.aestronglyMeasurable]
  have he : (fun a => ENNReal.ofReal (f a)) = fun a => ‖f a‖ₑ :=
    funext fun a => (Real.eNorm_eq_ofReal (hp a)).symm
  rw [he,ENNReal.ofReal_toReal hf.hasFiniteIntegral.ne]

theorem RealPredictable.reverse_unit (hr : ξ.RealPredictable R)
    (hp : ∀ ω a, 0 ≤ R ω a) (hb : ∀ ω a, ‖R ω a‖ₑ ≤ 1)
    (hm : ∀ ω, ξ.markMass (fun x => ‖x‖ₑ) R ω ≤ 1) :
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≤
      8 * ∫⁻ ω, min 1 (∫⁻ a, ‖R ω a‖ₑ ∂ξ.N ω) ∂P := by
  let _ := ξ.isProbability
  let C := ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P
  let Y := fun ω => ∫⁻ a, ‖R ω a‖ₑ ∂ξ.N ω
  have hC : C ≠ ∞ :=
    ne_top_of_le_ne_top (by simp : (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂P) ≠ ∞) (lintegral_mono hm)
  have hY := hr.test_enn (f := fun x => ‖x‖ₑ) measurable_id.eNorm
  have hi : (∫⁻ ω, ‖ξ.centered R ω‖ₑ ^ (2:ℝ) ∂P) ≤ C :=
    (ξ.isometry hr hC).trans (lintegral_mono fun ω => lintegral_mono fun a =>
      ENNReal.rpow_le_self_of_le_one (hb ω a) (by norm_num))
  have he : (∫⁻ ω, Y ω ∂P) = C := ξ.compensation hY
  apply (ENNReal.add_le_add_iff_left hC).mp
  rw [← two_mul,add_comm C]
  refine le_trans ?_ (add_le_add le_rfl hi)
  rw [← he,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞),
    ← lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ∞),
    ← lintegral_add_left' (show AEMeasurable (fun ω => 8 * min 1 (Y ω)) P from
      aemeasurable_const.mul (aemeasurable_const.min hY.aemeasurable))]
  apply lintegral_mono_ae
  filter_upwards [hr.integrable_sample hC] with ω hω
  have hu : ‖∫ a, R ω a ∂ξ.intensity‖ₑ ≤ 1 :=
    (eNorm_integral_le_lintegral_eNorm _).trans (hm ω)
  simpa only [Y,centered,eNorm_integral_nonneg_eq hω (hp ω)] using tail_le (∫ a, R ω a ∂ξ.N ω) _ hu

/-- The expected capped compensator is bounded by eight times the
expected capped sample sum, even when neither full expectation is finite. -/
theorem RealPredictable.reverse_cap (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (hb : ∀ x, w x ≤ 1)
    (hf : ∀ᵐ ω ∂P, ξ.markMass w R ω ≠ ∞) :
    (∫⁻ ω, min 1 (ξ.markMass w R ω) ∂P) ≤
      8 * ∫⁻ ω, min 1 (∫⁻ a, w (R ω a) ∂ξ.N ω) ∂P := by
  let S := ξ.markClip w R 1
  let U := fun ω a => (w (S ω a)).toReal
  have hu : ξ.RealPredictable U := (hr.markClip hw hz 1).realtest hw.ennreal_toReal
  have he (ω : Ω) (a) : ‖U ω a‖ₑ = w (S ω a) := by
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hb _))]
  have hm (ω) : ξ.markMass (fun x => ‖x‖ₑ) U ω ≤ 1 := by
    simp only [Noise.markMass,he]
    exact (hr.markClip_le hw hz 1 ω).trans (by simp)
  have h := hu.reverse_unit (fun _ _ => ENNReal.toReal_nonneg)
    (fun ω a => (he ω a).trans_le (hb _)) hm
  simp only [he] at h
  refine le_trans (lintegral_mono_ae ?_) (h.trans (mul_le_mul' le_rfl (lintegral_mono ?_)))
  · filter_upwards [hf] with ω hω
    exact le_of_eq (by simpa only [Nat.cast_one,Noise.markMass,S] using
      (hr.markClip_exact hw hz (show 0 < (1:ℕ) from Nat.zero_lt_one) hω).symm)
  · intro ω
    refine min_le_min le_rfl (lintegral_mono fun a => ?_)
    by_cases ha : (a.1,ω) ∈ ξ.markRegion w R 1 <;>
      simp [S,Noise.markClip,Noise.markOn,ha,hz]

theorem cutSquare_le_one (x : ℝ) : cutSquare x ≤ 1 :=
  ENNReal.rpow_le_one (min_le_left _ _) (by norm_num)

theorem RealPredictable.reverse_square (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) :
    (∫⁻ ω, min 1 (ξ.markMass cutSquare R ω) ∂P) ≤
      8 * ∫⁻ ω, min 1 (ENNReal.ofReal (∫ a, R ω a ^ 2 ∂ξ.N ω)) ∂P := by
  refine (hr.reverse_cap cutSquare_meas cutSquare_zero cutSquare_le_one hf).trans
    (mul_le_mul' le_rfl (lintegral_mono_ae ?_))
  filter_upwards [hr.sample_square hf] with ω hω
  apply min_le_min le_rfl
  rw [← Real.eNorm_eq_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    eNorm_integral_nonneg_eq hω (fun _ => sq_nonneg _)]
  refine lintegral_mono fun a => (cutSquare_le _).trans_eq ?_
  rw [markSquare,eNorm_pow,ENNReal.rpow_two]

end LevyIntegration.Noise
