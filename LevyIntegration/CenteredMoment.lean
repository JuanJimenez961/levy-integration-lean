module

public import LevyIntegration.Centered
public import LevyIntegration.LayerMoment

@[expose] public section

/-!
# Moments of a centered Poisson integral

Compensation controls the first moment. Given the second moment isometry,
splitting the integrand at the level t gives the two bounds in the
layer cake estimate for the intermediate exponents.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (ξ : Noise d P) {R : MarkField d Ω}

private theorem centered_integrable_ae (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω) ∧ Integrable (R ω) ξ.intensity := by
  have hn : ξ.MarkedPredictable (fun ω a => ‖R ω a‖ₑ) := by
    exact (show Measurable (fun z : ℝ => ‖z‖ₑ) from measurable_id.eNorm).comp hR.predictable
  have hfin : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.N ω ∂P) ≠ ∞ := (ξ.compensation hn) ▸ hf
  filter_upwards [ae_lt_top' hn.aemeasurable hfin,
    ae_lt_top hn.measurable_intensity hf] with ω h₁ h₂
  have hm : Measurable (R ω) := hR.measurable.comp measurable_prodMk_left
  exact ⟨⟨hm.aestronglyMeasurable, h₁⟩, ⟨hm.aestronglyMeasurable, h₂⟩⟩

theorem centered_aemeasurable (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    AEMeasurable (ξ.centered R) P := by
  have hp : ξ.MarkedPredictable (fun ω a => ENNReal.ofReal (R ω a)) :=
    hR.predictable.ennreal_ofReal
  have hn : ξ.MarkedPredictable (fun ω a => ENNReal.ofReal (-R ω a)) :=
    hR.predictable.neg.ennreal_ofReal
  have hm : AEMeasurable (fun ω => ∫ a, R ω a ∂ξ.N ω) P := by
    refine (hp.aemeasurable.ennreal_toReal.sub hn.aemeasurable.ennreal_toReal).congr ?_
    filter_upwards [ξ.centered_integrable_ae hR hf] with ω hω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω.1).symm
  exact hm.sub (hR.measurable.stronglyMeasurable.integral_prod_right
    (ν := ξ.intensity)).measurable.aemeasurable

/-- Compensation bounds each of the two terms defining the centered integral. -/
theorem centered_first (hR : ξ.RealPredictable R) :
    (∫⁻ ω, ‖ξ.centered R ω‖ₑ ∂P) ≤ 2 * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P := by
  have hn : ξ.MarkedPredictable (fun ω a => ‖R ω a‖ₑ) := by
    exact (show Measurable (fun z : ℝ => ‖z‖ₑ) from measurable_id.eNorm).comp hR.predictable
  calc
    _ ≤ ∫⁻ ω, ((∫⁻ a, ‖R ω a‖ₑ ∂ξ.N ω) + ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity) ∂P := by
      apply lintegral_mono
      intro ω
      exact eNorm_sub_le.trans (add_le_add
        (eNorm_integral_le_lintegral_eNorm _) (eNorm_integral_le_lintegral_eNorm _))
    _ = _ := by rw [lintegral_add_left' hn.aemeasurable, ξ.compensation hn, two_mul]

private def keep (s : Set ℝ) (R : MarkField d Ω) : MarkField d Ω :=
  fun ω a => s.indicator id (R ω a)

private theorem keep_predictable (hR : ξ.RealPredictable R) {s : Set ℝ}
    (hs : MeasurableSet s) : ξ.RealPredictable (keep s R) :=
  ⟨(measurable_id.indicator hs).comp hR.measurable,
    (measurable_id.indicator hs).comp hR.predictable⟩

private theorem keep_finite (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) (s : Set ℝ) :
    (∫⁻ ω, ∫⁻ a, ‖keep s R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
  dsimp only [keep]
  by_cases h : R ω a ∈ s <;> simp [h]

private theorem centered_keep_split (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂P, ξ.centered R ω = ξ.centered (keep s R) ω + ξ.centered (keep sᶜ R) ω := by
  filter_upwards [ξ.centered_integrable_ae (ξ.keep_predictable hR hs) (ξ.keep_finite hf s),
    ξ.centered_integrable_ae (ξ.keep_predictable hR hs.compl) (ξ.keep_finite hf sᶜ)]
    with ω h₁ h₂
  have he (a : Mark d) : R ω a = keep s R ω a + keep sᶜ R ω a := by
    by_cases h : R ω a ∈ s <;> simp [keep, h]
  have he' (μ : Measure (Mark d)) (hi : Integrable (keep s R ω) μ)
      (hj : Integrable (keep sᶜ R ω) μ) :
      (∫ a, R ω a ∂μ) = (∫ a, keep s R ω a ∂μ) + ∫ a, keep sᶜ R ω a ∂μ := by
    rw [← integral_add hi hj]
    exact integral_congr_ae (ae_of_all _ he)
  unfold centered
  rw [he' _ h₁.1 h₂.1, he' _ h₁.2 h₂.2]
  ring

private theorem keep_integral (hR : ξ.RealPredictable R) {s : Set ℝ} (hs : MeasurableSet s)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ∫⁻ a, ‖keep s R ω a‖ₑ ^ p ∂ξ.intensity ∂P) =
      ∫⁻ z in {z | Function.uncurry R z ∈ s}, ‖Function.uncurry R z‖ₑ ^ p
        ∂P.prod ξ.intensity := by
  have ht := hs.preimage hR.measurable
  have hm := (hR.measurable.eNorm.pow_const p).indicator ht
  change _ = ∫⁻ z in Function.uncurry R ⁻¹' s, ‖Function.uncurry R z‖ₑ ^ p
    ∂P.prod ξ.intensity
  rw [← lintegral_indicator ht, lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro a
  by_cases h : R ω a ∈ s <;> simp [keep, Function.uncurry, h, ENNReal.zero_rpow_of_pos hp]

private theorem half_tail {X : Ω → ℝ} (hX : AEMeasurable X P) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    P {ω | t / 2 ≤ |X ω|} ≤
      ENNReal.ofReal (1 / (t / 2) ^ k) * ∫⁻ ω, ‖X ω‖ₑ ^ k ∂P := by
  have ht' : 0 < (t / 2) ^ k := by positivity
  have h := meas_ge_le_lintegral_div (hX.eNorm.pow_const k)
    (ENNReal.ofReal_pos.mpr ht').ne' ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos ht', ENNReal.ofReal_one, one_div, mul_comm, ← div_eq_mul_inv]
  refine (measure_mono ?_).trans h
  intro ω hω
  change ENNReal.ofReal ((t / 2) ^ k) ≤ ‖X ω‖ₑ ^ k
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hω k)

private theorem centered_large_tail (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    {t : ℝ} (ht : 0 < t) {s : Set ℝ} (hs : MeasurableSet s) :
    P {ω | t / 2 ≤ |ξ.centered (keep s R) ω|} ≤
      ENNReal.ofReal (4 / t) * ∫⁻ z in {z | Function.uncurry R z ∈ s},
        ‖Function.uncurry R z‖ₑ ∂P.prod ξ.intensity := by
  have hK := ξ.keep_predictable hR hs
  have h₁ := half_tail (ξ.centered_aemeasurable hK (ξ.keep_finite hf s)) ht 1
  have he := ξ.keep_integral hR hs zero_lt_one
  simp only [pow_one] at h₁
  simp only [ENNReal.rpow_one] at he
  refine (h₁.trans (mul_le_mul' le_rfl (ξ.centered_first hK))).trans_eq ?_
  rw [he, ← mul_assoc]
  have hcoeff : ENNReal.ofReal (1 / (t / 2)) * 2 = ENNReal.ofReal (4 / t) := by
    have heq : 1 / (t / 2) * 2 = 4 / t := by field_simp; ring
    rw [← heq, ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [hcoeff]

private theorem centered_small_tail (his : ξ.Isometry) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    {t : ℝ} (ht : 0 < t) {s : Set ℝ} (hs : MeasurableSet s) :
    P {ω | t / 2 ≤ |ξ.centered (keep s R) ω|} ≤
      ENNReal.ofReal (4 / t ^ 2) * ∫⁻ z in {z | Function.uncurry R z ∈ s},
        ‖Function.uncurry R z‖ₑ ^ (2:ℝ) ∂P.prod ξ.intensity := by
  have hK := ξ.keep_predictable hR hs
  have hfin := ξ.keep_finite hf s
  have h₂ := half_tail (ξ.centered_aemeasurable hK hfin) ht 2
  have he := ξ.keep_integral hR hs (by norm_num : (0:ℝ) < 2)
  have his' := his hK hfin
  simp only [ENNReal.rpow_two] at his' he ⊢
  refine (h₂.trans (mul_le_mul' le_rfl his')).trans_eq ?_
  rw [he, show 1 / (t / 2) ^ 2 = 4 / t ^ 2 by field_simp; ring]

/-- Split at the input size t. The centered integral can exceed t only if
at least one of the two parts has absolute value at least t/2. -/
theorem centered_tail (his : ξ.Isometry) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) (t : ℝ) (ht : 0 < t) :
    P {ω | t < |ξ.centered R ω|} ≤
      ENNReal.ofReal (4 / t) * (∫⁻ z in {z | t < |Function.uncurry R z|},
        ‖Function.uncurry R z‖ₑ ∂P.prod ξ.intensity) +
      ENNReal.ofReal (4 / t ^ 2) * (∫⁻ z in {z | |Function.uncurry R z| ≤ t},
        ‖Function.uncurry R z‖ₑ ^ (2:ℝ) ∂P.prod ξ.intensity) := by
  let s := {x : ℝ | t < |x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hsc : sᶜ = {x : ℝ | |x| ≤ t} := by ext; simp [s]
  have hlarge := ξ.centered_large_tail hR hf ht hs
  have hsmall := ξ.centered_small_tail his hR hf ht hs.compl
  rw [hsc] at hsmall
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add hlarge hsmall))
  rw [← hsc]
  filter_upwards [ξ.centered_keep_split hR hf hs] with ω hω
  intro he
  change t < |ξ.centered R ω| at he
  rw [hω] at he
  change t / 2 ≤ |ξ.centered (keep s R) ω| ∨ t / 2 ≤ |ξ.centered (keep sᶜ R) ω|
  have hsum := he.trans_le (abs_add_le _ _)
  by_cases h : t / 2 ≤ |ξ.centered (keep s R) ω|
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- The moment bound for integrable predictable integrands. The only
additional input is the second moment estimate for the same noise. -/
theorem centered_moment (his : ξ.Isometry) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ {R : MarkField d Ω}, ξ.RealPredictable R →
      (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ →
      (∫⁻ ω, ‖ξ.centered R ω‖ₑ ^ p ∂P) ≤
        C * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P := by
  rcases hp.eq_or_lt with h | hp
  · subst p
    refine ⟨2, fun {R} hR _ => ?_⟩
    simpa only [ENNReal.rpow_one, ENNReal.coe_ofNat] using ξ.centered_first hR
  rcases hp2.eq_or_lt with h | hp2
  · subst p
    refine ⟨1, fun {R} hR hf => ?_⟩
    simpa only [ENNReal.coe_one, one_mul] using his hR hf
  let _ := ξ.isProbability
  refine ⟨(ENNReal.ofReal (4 * p / (p - 1) + 4 * p / (2 - p))).toNNReal, ?_⟩
  intro R hR hf
  have hbound := layer_moment hp hp2 (ξ.centered_aemeasurable hR hf)
    hR.measurable (ξ.centered_tail his hR hf)
  rw [lintegral_prod _ (hR.measurable.eNorm.pow_const p).aemeasurable] at hbound
  rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  exact hbound

end LevyIntegration.Noise
