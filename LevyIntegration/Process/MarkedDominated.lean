module

public import LevyIntegration.Process.MarkedLimit

@[expose] public section

/-! # Dominated convergence for compensated marked integrals -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R F : MarkField d Ω} {U : ℕ → MarkField d Ω} {B : ℝ≥0∞}

theorem mark_moment_mono {p : ℝ} (hp : 0 ≤ p) (hb : B ≠ ∞)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞)
    (h : ∀ ω a, ‖F ω a‖ₑ ≤ B * ‖R ω a‖ₑ) :
    (∫⁻ ω, ∫⁻ a, ‖F ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞ := by
  have hc := ENNReal.rpow_ne_top_of_nonneg hp hb
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hf) ?_
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun a => (ENNReal.rpow_le_rpow (h ω a) hp).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hp)

theorem mark_first_mono (hb : B ≠ ∞)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (h : ∀ ω a, ‖F ω a‖ₑ ≤ B * ‖R ω a‖ₑ) :
    (∫⁻ ω, ∫⁻ a, ‖F ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  simpa only [ENNReal.rpow_one] using mark_moment_mono (ξ := ξ) (R := R)
    (show (0:ℝ) ≤ 1 by norm_num) hb (by simpa only [ENNReal.rpow_one] using hf) h

/-- Integrable predictable approximants with a common L² envelope converge
in mean square to the compensated integral of the limiting field. -/
theorem CompensatedL2.dominated_limit {I : Ω → ℝ} (hi : ξ.CompensatedL2 F I)
    (hF : ξ.RealPredictable F) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hu : ∀ n, ξ.RealPredictable (U n))
    (h1 : ∀ n, (∫⁻ ω, ∫⁻ a, ‖U n ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (hb : B ≠ ∞) (hbound : ∀ n ω a, ‖U n ω a - F ω a‖ₑ ≤ B * ‖R ω a‖ₑ)
    (hl : ∀ᵐ ω ∂P, ∀ a, Tendsto (fun n => U n ω a) atTop (𝓝 (F ω a))) :
    Tendsto (fun n => ∫⁻ ω, ‖ξ.centered (U n) ω - I ω‖ₑ ^ (2:ℝ) ∂P) atTop (𝓝 0) := by
  let D := fun n (z : Ω × Mark d) => ‖U n z.1 z.2 - F z.1 z.2‖ₑ ^ (2:ℝ)
  have hm n : Measurable (D n) := ((hu n).difference hF).measurable.eNorm.pow_const _
  let W := fun z : Ω × Mark d => (B * ‖R z.1 z.2‖ₑ) ^ (2:ℝ)
  have hw : (∫⁻ z, W z ∂P.prod ξ.intensity) ≠ ∞ := by
    simp only [W, ENNReal.rpow_two, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hb),
      lintegral_prod (fun z : Ω × Mark d => ‖R z.1 z.2‖ₑ ^ (2:ℕ))
        (hR.measurable.eNorm.pow_const (2:ℕ)).aemeasurable]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hb) (by simpa only [ENNReal.rpow_two] using hf)
  have hlim : Tendsto (fun n => ∫⁻ z, D n z ∂P.prod ξ.intensity) atTop
      (𝓝 (∫⁻ _ : Ω × Mark d, (0:ℝ≥0∞) ∂P.prod ξ.intensity)) := by
    refine tendsto_lintegral_of_dominated_convergence W hm
      (fun n => ae_of_all _ fun z => ENNReal.rpow_le_rpow (hbound n z.1 z.2)
        (by norm_num)) hw ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl] with z hz
    simpa only [sub_self,eNorm_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
      using ((hz z.2).sub_const (F z.1 z.2)).eNorm.ennrpow_const 2
  rw [lintegral_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => ?_)
  rw [lintegral_prod _ (hm n).aemeasurable]
  exact hi.2.2 (hu n) (h1 n)

end LevyIntegration.Noise
