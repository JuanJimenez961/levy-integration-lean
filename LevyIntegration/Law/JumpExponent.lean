module

public import LevyIntegration.Law.Window
public import LevyIntegration.Approximants
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Integrability of the jump term in the characteristic exponent

Taylor's estimate controls small transformed marks. Outside the unit
interval the correction vanishes and the Fourier character has norm one.
-/

open MeasureTheory Filter Set Complex
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

/-- Jump term in the Lévy–Khintchine exponent for the fixed truncation χ. -/
def jumpTerm (u x : ℝ) : ℂ := phase u x - 1 - ↑(χ x * u) * I

@[simp] theorem jumpTerm_zero (u : ℝ) : jumpTerm u 0 = 0 := by simp [jumpTerm,χ]

theorem measurable_jumpTerm (u : ℝ) : Measurable (jumpTerm u) :=
  ((phase_continuous u).measurable.sub measurable_const).sub
    ((Complex.continuous_ofReal.measurable.comp (measurable_χ.mul_const _)).mul_const _)

theorem norm_jumpTerm_le (u x : ℝ) :
    ‖jumpTerm u x‖ ≤ (3 * u ^ 2 + 2) * (min 1 |x|) ^ 2 := by
  have hphase : ‖phase u x - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    norm_num
  by_cases h : |x| ≤ 1
  · rw [min_eq_right h, sq_abs, jumpTerm, show χ x = x from ite_eq_left h]
    have he : ‖(↑(x * u) * I : ℂ)‖ = |x*u| := by simp
    by_cases ht : |x*u| ≤ 1
    · apply (Complex.norm_exp_sub_one_sub_id_le (he.trans_le ht)).trans
      rw [he, sq_abs, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg x)]
    · apply (norm_sub_le _ _).trans
      rw [he]
      have ht' := lt_of_not_ge ht
      have hs : |x*u| ≤ x ^ 2 * u ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        nlinarith
      nlinarith [sq_nonneg x]
  · rw [min_eq_left (le_of_not_ge h), jumpTerm, show χ x = 0 from ite_eq_right h]
    simp only [zero_mul, ofReal_zero, sub_zero, one_pow, mul_one]
    nlinarith [sq_nonneg u]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem jumpTerm_integrable (hm : Measurable f)
    (hf : (∫⁻ z, (min 1 ‖f z‖ₑ) ^ (2:ℝ) ∂μ) ≠ ∞) (u : ℝ) :
    Integrable (fun z => jumpTerm u (f z)) μ := by
  refine ⟨((measurable_jumpTerm u).comp hm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lt_top_iff_ne_top]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := 3 * u ^ 2 + 2)) hf) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  have h := ENNReal.ofReal_le_ofReal (norm_jumpTerm_le u (f z))
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow
      (by positivity : 0 ≤ min 1 |f z|), ENNReal.ofReal_min, ENNReal.ofReal_one,
      ← Real.eNorm_eq_ofReal_abs] at h
  simpa only [ENNReal.rpow_two] using h

def activeMarks (f : X → ℝ) (n : ℕ) : Set X :=
  {z | 1 / ((n:ℝ) + 1) < |f z|}

theorem activeMarks_measurable (hm : Measurable f) (n : ℕ) :
    MeasurableSet (activeMarks f n) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)

theorem activeMarks_finite (hm : Measurable f)
    (hf : (∫⁻ z, (min 1 ‖f z‖ₑ) ^ (2:ℝ) ∂μ) ≠ ∞) (n : ℕ) :
    μ (activeMarks f n) ≠ ∞ := by
  have hn : ((n:ℝ≥0∞)+1) ^ (2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)
  rw [← setLIntegral_one, ← lintegral_indicator (activeMarks_measurable hm n)]
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hn hf)
  rw [← lintegral_const_mul' _ _ hn]
  exact lintegral_mono fun z => above_count_bound n (f z)

theorem jumpTerm_limit (hm : Measurable f)
    (hf : (∫⁻ z, (min 1 ‖f z‖ₑ) ^ (2:ℝ) ∂μ) ≠ ∞) (u : ℝ) :
    Tendsto (fun n => ∫ z in activeMarks f n, jumpTerm u (f z) ∂μ)
      atTop (𝓝 (∫ z, jumpTerm u (f z) ∂μ)) := by
  have hi := jumpTerm_integrable hm hf u
  simp_rw [← integral_indicator (activeMarks_measurable hm _)]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖jumpTerm u (f z)‖)
    (fun n => (hi.indicator (activeMarks_measurable hm n)).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · by_cases h : z ∈ activeMarks f n <;> simp [h]
  · by_cases h : f z = 0
    · simp [indicator,activeMarks,h]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
        (abs_pos.mpr h)] with n hn
      exact (indicator_of_mem (show z ∈ activeMarks f n from hn) (fun y => jumpTerm u (f y))).symm

end LevyIntegration
