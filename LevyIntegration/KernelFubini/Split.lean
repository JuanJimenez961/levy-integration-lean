module

public import LevyIntegration.Marked.Jump
public import LevyIntegration.Fubini.Bounds

@[expose] public section

/-! # Changing the jump truncation under pathwise integrability -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

theorem RealPredictable.split_integrable (hr : ξ.RealPredictable R)
    (hf : MemLp (S ω) 2 ξ.intensity) (hl : Integrable ((R-S) ω) ξ.intensity) :
    ξ.markMass cutSquare R ω ≠ ∞ ∧ Integrable ((Noise.clipped R-S) ω) ξ.intensity := by
  let f := fun a => (min 1 |R ω a|)^2
  have hu := (hf.integrable_sq.add hl.abs).const_mul 4
  have hb (a : Mark d) : f a + |above 0 (R ω a)| ≤
      4 * (S ω a ^ 2 + |(R-S) ω a|) := by
    simpa only [f,Pi.sub_apply,add_sub_cancel] using truncation_split_bound (S ω a) ((R-S) ω a)
  have hi : Integrable f ξ.intensity := by
    refine hu.mono' ((measurable_const.min
      (continuous_abs.measurable.comp (hr.path ω))).pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f a from sq_nonneg _)]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hb a)
  have ht : Integrable (retain R 0 ω) ξ.intensity := by
    refine hu.mono' ((hr.truncate 0).path ω).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hb a)
  constructor
  · refine ne_top_of_le_ne_top hi.hasFiniteIntegral.ne (lintegral_mono fun a => ?_)
    simp only [cutSquare,f,eNorm_pow,ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (show 0 ≤ min 1 |R ω a| by positivity),ENNReal.ofReal_min,ENNReal.ofReal_one]
    exact le_rfl
  have he : Noise.clipped R - S = R-S-retain R 0 := by
    have he' : Noise.clipped R = R-retain R 0 :=
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (clipped_split R))
    rw [he']
    abel
  rw [he]
  exact hl.sub ht

theorem LocalCompensated.change_truncation_of_correction (hi : ξ.LocalCompensated S I)
    (hr : ξ.RealPredictable R) (ht : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, Integrable ((clipped R-S) ω) ξ.intensity) :
    ξ.MarkedJump R (fun ω => I ω + (∫ a, (R-S) ω a ∂ξ.N ω) -
        ∫ a, (clipped R-S) ω a ∂ξ.intensity) := by
  have he : ∀ᵐ ω ∂P, ξ.markMass (fun x => ‖x‖ₑ) (clipped R-S) ω ≠ ∞ :=
    hc.mono fun _ h => h.hasFiniteIntegral.ne
  obtain ⟨J,hj⟩ := hr.exists_markedJump ht
  have hs := hr.clipped.difference hi.predictable
  apply hj.congr
  filter_upwards [(hj.small.sub hi).eq_centered he,hr.retained_integrable ht,
    hs.sample_integrable he] with ω hω hf' he'
  have h : R - S = retain R 0 + (clipped R - S) := by
    rw [← add_sub_assoc,clipped_split]
  have hsum : (∫ a, (R-S) ω a ∂ξ.N ω) =
      ξ.largeSum R ω + ∫ a, (clipped R-S) ω a ∂ξ.N ω := by
    rw [h,Pi.add_apply]
    exact integral_add' (hf' 0) he'
  simp only [Pi.sub_apply,centered] at hω
  rw [hsum]
  simp only [Pi.sub_apply]
  linarith only [hω]

theorem LocalCompensated.change_truncation (hi : ξ.LocalCompensated S I)
    (hr : ξ.RealPredictable R) (hl : ∀ᵐ ω ∂P, Integrable ((R-S) ω) ξ.intensity) :
    (∀ᵐ ω ∂P, Integrable ((clipped R-S) ω) ξ.intensity) ∧
      ξ.MarkedJump R (fun ω => I ω + (∫ a, (R-S) ω a ∂ξ.N ω) -
        ∫ a, (clipped R-S) ω a ∂ξ.intensity) := by
  have hf := (hi.finite.and hl).mono fun ω h =>
    hr.split_integrable ((hi.predictable.square_path_iff ω).mp h.1) h.2
  have hc := hf.mono fun _ h => h.2
  have ht := hf.mono fun _ h => h.1
  exact ⟨hc,hi.change_truncation_of_correction hr ht hc⟩

end LevyIntegration.Noise
