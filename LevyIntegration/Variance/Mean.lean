module

public import LevyIntegration.CompensatedL2

@[expose] public section

/-!
# Expectation of compensated integrals

Compensation applies separately to the positive and negative parts of an
integrable predictable mark field. For a square integrable field the retained
integrals converge in mean square, hence in mean, on the probability space.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {I : Ω → ℝ}

private theorem expected_mark_integral (N : Ω → Measure (Mark d))
    (hi : ∀ᵐ ω ∂P, Integrable (R ω) (N ω))
    (hp : AEMeasurable (fun ω => ∫⁻ a, ENNReal.ofReal (R ω a) ∂N ω) P)
    (hn : AEMeasurable (fun ω => ∫⁻ a, ENNReal.ofReal (-R ω a) ∂N ω) P)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂N ω ∂P) ≠ ∞) :
    Integrable (fun ω => ∫ a, R ω a ∂N ω) P ∧
      (∫ ω, ∫ a, R ω a ∂N ω ∂P) =
        (∫⁻ ω, ∫⁻ a, ENNReal.ofReal (R ω a) ∂N ω ∂P).toReal -
        (∫⁻ ω, ∫⁻ a, ENNReal.ofReal (-R ω a) ∂N ω ∂P).toReal := by
  have h₁ : (∫⁻ ω, ∫⁻ a, ENNReal.ofReal (R ω a) ∂N ω ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h₂ : (∫⁻ ω, ∫⁻ a, ENNReal.ofReal (-R ω a) ∂N ω ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hpi := integrable_toReal_of_lintegral_ne_top hp h₁
  have hni := integrable_toReal_of_lintegral_ne_top hn h₂
  have he : (fun ω => ∫ a, R ω a ∂N ω) =ᵐ[P] fun ω =>
      (∫⁻ a, ENNReal.ofReal (R ω a) ∂N ω).toReal -
      (∫⁻ a, ENNReal.ofReal (-R ω a) ∂N ω).toReal := by
    filter_upwards [hi] with ω h using integral_eq_lintegral_pos_part_sub_lintegral_neg_part h
  refine ⟨(hpi.sub hni).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hpi hni, integral_toReal hp (ae_lt_top' hp h₁),
    integral_toReal hn (ae_lt_top' hn h₂)]

/-- Signed compensation for a predictable mark field of finite first moment. -/
theorem centered_mean (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    Integrable (ξ.centered R) P ∧ (∫ ω, ξ.centered R ω ∂P) = 0 := by
  have hp := hR.test_enn (f := ENNReal.ofReal) (by fun_prop)
  have hn := hR.test_enn (f := fun r => ENNReal.ofReal (-r)) (by fun_prop)
  have he := ξ.compensation (hR.test_enn (f := fun r => ‖r‖ₑ) (by fun_prop))
  obtain ⟨hs,hs'⟩ := expected_mark_integral ξ.N (hR.integrable_sample hf)
    hp.aemeasurable hn.aemeasurable (he.trans_ne hf)
  obtain ⟨hm,hm'⟩ := expected_mark_integral (fun _ => ξ.intensity) (hR.integrable_path hf)
    hp.measurable_intensity.aemeasurable hn.measurable_intensity.aemeasurable hf
  refine ⟨hs.sub hm, ?_⟩
  unfold centered
  rw [integral_sub hs hm, hs', hm', ξ.compensation hp, ξ.compensation hn, sub_self]

theorem CompensatedL2.memLp_two (hi : ξ.CompensatedL2 R I) : MemLp I 2 P := by
  change eLpNorm I 2 P < ∞
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hi.1.aestronglyMeasurable, ENNReal.toReal_ofNat]
  exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hi.2.1)

theorem CompensatedL2.integrable (hi : ξ.CompensatedL2 R I) : Integrable I P := by
  let _ := ξ.isProbability
  exact hi.memLp_two.integrable (by norm_num)

/-- The integral has mean zero even if the mark field does not have a finite first moment. -/
theorem CompensatedL2.mean_zero (hi : ξ.CompensatedL2 R I) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    (∫ ω, I ω ∂P) = 0 := by
  let _ := ξ.isProbability
  let X := fun j => ξ.centered (retain R j)
  have hx := fun j => centered_mean (hR.truncate j)
    (retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) j hf)
  have h2 : Tendsto (fun j => eLpNorm (X j - I) 2 P) atTop (𝓝 0) := by
    have he (j : ℕ) : eLpNorm (X j - I) 2 P =
        (∫⁻ ω, ‖X j ω - I ω‖ₑ ^ (2:ℝ) ∂P) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        ((hx j).1.sub hi.integrable).aestronglyMeasurable, ENNReal.toReal_ofNat]
      rfl
    simp_rw [he]
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using
      (hi.square_limit hR hf).ennrpow_const (1/2)
  have h1 : Tendsto (fun j => eLpNorm (X j - I) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have h := tendsto_integral_of_L1' I (F := X) (Eventually.of_forall fun j => (hx j).1) h1
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun j => (hx j).2.symm)

end LevyIntegration.Noise
