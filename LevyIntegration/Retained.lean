module

public import LevyIntegration.RealMark
public import LevyIntegration.CenteredMoment

@[expose] public section

/-! # Uniform moment estimates for retained jumps -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}

theorem retain_first_le (hp : 1 ≤ p) (n : ℕ) (x : ℝ) :
    ‖above n x‖ₑ ≤ ((n:ℝ≥0∞)+1)^p * ‖x‖ₑ^p := by
  unfold above
  split
  · rename_i h
    have ht := ENNReal.ofReal_le_ofReal ((div_lt_iff₀' (by positivity)).mp h).le
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ← Real.eNorm_eq_ofReal_abs] at ht
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp)]
    refine le_trans (le_mul_of_one_le_left' (show 1 ≤ (n:ℝ≥0∞)+1 from le_add_self)) ?_
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le ht hp
  · simp

theorem retain_first_finite (hp : 1 ≤ p) (j : ℕ)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞) :
    (∫⁻ ω, ∫⁻ a, ‖retain R j ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  have hb : ((j:ℝ≥0∞)+1)^p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) (by simp)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hb hf) ?_
  rw [← lintegral_const_mul' _ _ hb]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← lintegral_const_mul' _ _ hb]
  exact lintegral_mono fun _ => retain_first_le hp j _

def Noise.retainedSum (ξ : Noise d P) (p : ℝ) (R : MarkField d Ω) (j : ℕ) (ω : Ω) : ℝ :=
  if 1 ≤ p then ξ.centered (retain R j) ω else ∫ a, retain R j ω a ∂ξ.N ω

theorem retain_power_le (hp : 0 < p) (j : ℕ) (ξ : Noise d P) (R : MarkField d Ω) :
    (∫⁻ ω, ∫⁻ a, ‖retain R j ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≤
      ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P :=
  lintegral_mono fun _ => lintegral_mono fun _ =>
    ENNReal.rpow_le_rpow (above_le _ _) hp.le

theorem Noise.retained_moment (ξ : Noise d P) (his : ξ.Isometry) (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {R : MarkField d Ω}, ξ.RealPredictable R →
      (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞ → ∀ j : ℕ,
      AEMeasurable (ξ.retainedSum p R j) P ∧
      (∫⁻ ω, ‖ξ.retainedSum p R j ω‖ₑ ^ p ∂P) ≤
        C * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P := by
  by_cases hp1 : 1 ≤ p
  · obtain ⟨C,hC⟩ := ξ.centered_moment his hp1 hp2
    refine ⟨C+1, by positivity, fun {R} hR hf j => ?_⟩
    have hj := retain_first_finite hp1 j hf
    unfold retainedSum
    simp only [hp1, ↓reduceIte]
    exact ⟨ξ.centered_aemeasurable (hR.truncate j) hj,
      (hC (hR.truncate j) hj).trans (mul_le_mul' (ENNReal.coe_le_coe.mpr le_self_add)
        (retain_power_le hp j ξ R))⟩
  · refine ⟨1, zero_lt_one, fun {R} hR hf j => ?_⟩
    have hr := hR.truncate j
    have hm := hr.test_enn (f := fun x => ‖x‖ₑ ^ p) (by fun_prop)
    have hl := retain_power_le hp j ξ R
    have hi := ξ.poisson_integrable_ae hp (le_of_not_ge hp1) hr.path hm
      (ne_top_of_le_ne_top hf hl)
    unfold retainedSum
    simp only [hp1, ↓reduceIte, ENNReal.coe_one, one_mul]
    exact ⟨hr.sample_meas hi, (ξ.poisson_moment_le hp (le_of_not_ge hp1) hr.path hm).trans hl⟩

end LevyIntegration
