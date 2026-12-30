module

public import LevyIntegration.Marked.Jump

@[expose] public section

/-! # The defect of additivity of canonical truncation -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

def markDefect (R S : MarkField d Ω) := clipped (R-S) - (clipped R - clipped S)

theorem RealPredictable.defect (hr : ξ.RealPredictable R) (hs : ξ.RealPredictable S) :
    ξ.RealPredictable (markDefect R S) :=
  (hr.difference hs).clipped.difference (hr.clipped.difference hs.clipped)

theorem RealPredictable.defect_bound (hr : ξ.RealPredictable R) (hs : ξ.RealPredictable S)
    (ω : Ω) :
    ξ.markMass (fun x => ‖x‖ₑ) (markDefect R S) ω + ξ.markMass cutSquare (R-S) ω ≤
      16 * (ξ.markMass cutSquare R ω + ξ.markMass cutSquare S ω) := by
  have hm : Measurable (fun a => cutSquare (R ω a)) := cutSquare_meas.comp (hr.path ω)
  unfold Noise.markMass
  rw [← lintegral_add_left ((hr.defect hs).path ω).eNorm,← lintegral_add_left hm,
    ← lintegral_const_mul' _ _ (show (16:ℝ≥0∞) ≠ ∞ by norm_num)]
  refine lintegral_mono fun a => ?_
  simp only [markDefect,Noise.clipped,Pi.sub_apply,show ∀ x y z : ℝ, x-(y-z) = x-y+z by intros; ring]
  exact cutoff_error_le _ _

theorem RealPredictable.defect_finite (hr : ξ.RealPredictable R) (hs : ξ.RealPredictable S)
    (hf : ξ.markMass cutSquare R ω ≠ ∞) (hg : ξ.markMass cutSquare S ω ≠ ∞) :
    ξ.markMass (fun x => ‖x‖ₑ) (markDefect R S) ω ≠ ∞ ∧
    ξ.markMass cutSquare (R-S) ω ≠ ∞ :=
  ENNReal.add_ne_top.mp (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hf,hg⟩))
    (hr.defect_bound hs ω))

theorem RealPredictable.defect_integrable (hr : ξ.RealPredictable R) (hs : ξ.RealPredictable S)
    (hf : ξ.markMass cutSquare R ω ≠ ∞) (hg : ξ.markMass cutSquare S ω ≠ ∞) :
    Integrable (markDefect R S ω) ξ.intensity :=
  ⟨((hr.defect hs).path ω).aestronglyMeasurable,by
    rw [hasFiniteIntegral_def]
    exact lt_top_iff_ne_top.mpr (hr.defect_finite hs hf hg).1⟩

omit m in
theorem defect_raw (R S : MarkField d Ω) :
    markDefect R S = retain R 0 - retain S 0 - retain (R-S) 0 := by
  have h (U : MarkField d Ω) : clipped U = U - retain U 0 := by
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (clipped_split U))
  unfold markDefect
  rw [h,h,h]
  abel

/-- At jump level subtraction produces the negative compensator of the
defect. This cancels the positive correction in the finite variation part. -/
theorem MarkedJump.sub (hi : ξ.MarkedJump R I) (hj : ξ.MarkedJump S J) :
    ξ.MarkedJump (R-S)
      (fun ω => I ω - J ω - ∫ a, markDefect R S ω a ∂ξ.intensity) := by
  have hr := hi.predictable
  have hs := hj.predictable
  have hf := (hi.finite.and hj.finite).mono fun _ h => hr.defect_finite hs h.1 h.2
  have hu : ξ.RealPredictable (R-S) := hr.difference hs
  obtain ⟨K,hk⟩ := hu.exists_markedJump (hf.mono fun _ h => h.2)
  have he := (hk.small.sub (hi.small.sub hj.small)).eq_centered (R := markDefect R S)
    (hf.mono fun _ h => h.1)
  apply hk.congr
  filter_upwards [hr.retained_integrable hi.finite,hs.retained_integrable hj.finite,
    hu.retained_integrable hk.finite,he] with ω h₁ h₂ h₃ h
  have hv : (∫ a, markDefect R S ω a ∂ξ.N ω) =
      ξ.largeSum R ω - ξ.largeSum S ω - ξ.largeSum (R-S) ω := by
    rw [defect_raw,Pi.sub_apply,Pi.sub_apply,integral_sub' ((h₁ 0).sub (h₂ 0)) (h₃ 0),
      integral_sub' (h₁ 0) (h₂ 0)]
    rfl
  simp only [Pi.sub_apply,centered,hv] at h
  linarith only [h]

end LevyIntegration.Noise
