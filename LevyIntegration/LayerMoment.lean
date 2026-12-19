module

public import LevyIntegration.Integrable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section

/-!
# A moment estimate from two tail estimates

For 1 < p < 2, apply the layer cake identity to |X|. Tonelli reduces the
large and small input contributions to integrals of powers of t on the
two sides of |f|. The end points p = 1 and p = 2 are excluded.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration

variable {p : ℝ}

private def largeLayer (p t x : ℝ) : ℝ≥0∞ :=
  if t < |x| then ENNReal.ofReal (t ^ (p - 2)) * ‖x‖ₑ else 0

private def smallLayer (p t x : ℝ) : ℝ≥0∞ :=
  if |x| ≤ t then ENNReal.ofReal (t ^ (p - 3)) * ‖x‖ₑ ^ (2:ℝ) else 0

private theorem largeLayer_integral (hp : 1 < p) (x : ℝ) :
    (∫⁻ t in Ioi 0, largeLayer p t x) = ENNReal.ofReal (1 / (p - 1)) * ‖x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases hx : x = 0
  · simp [hx, largeLayer, ENNReal.zero_rpow_of_pos hp0]
  have hx' := abs_pos.mpr hx
  have hpow : -1 < p - 2 := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx'.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hpow)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 |x|)] fun t : ℝ => t ^ (p - 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have he : (fun t => largeLayer p t x) = (Iio |x|).indicator
      (fun t => ENNReal.ofReal (t ^ (p - 2)) * ‖x‖ₑ) := by
    ext t
    simp only [largeLayer, indicator, mem_Iio]
  have hs : Iio |x| ∩ Ioi (0:ℝ) = Ioo 0 |x| := by ext; simp [and_comm]
  rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    hs, Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_mul_const' _ _ eNorm_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hx'.le, integral_rpow (Or.inl hpow),
    show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (sub_pos.mpr hp).ne', sub_zero,
    ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos hx',
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hx'.le _) (sub_pos.mpr hp).le),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (sub_pos.mpr hp).le)]
  congr 1
  rw [div_mul_eq_mul_div, ← Real.rpow_add_one hx'.ne', sub_add_cancel]
  ring

private theorem smallLayer_integral (hp : 1 < p) (hp2 : p < 2) (x : ℝ) :
    (∫⁻ t in Ioi 0, smallLayer p t x) = ENNReal.ofReal (1 / (2 - p)) * ‖x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases hx : x = 0
  · simp [hx, smallLayer, ENNReal.zero_rpow_of_pos hp0]
  have hx' := abs_pos.mpr hx
  have hpow : p - 3 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt hpow hx'
  have hn : 0 ≤ᵐ[volume.restrict (Ioi |x|)] fun t : ℝ => t ^ (p - 3) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hx'.trans ht).le _
  have he : (fun t => smallLayer p t x) = (Ici |x|).indicator
      (fun t => ENNReal.ofReal (t ^ (p - 3)) * ‖x‖ₑ ^ (2:ℝ)) := by
    ext t
    simp only [smallLayer, indicator, mem_Ici]
  have hs : Ici |x| ∩ Ioi (0:ℝ) = Ici |x| :=
    inter_eq_self_of_subset_left (fun _ ht => hx'.trans_le ht)
  rw [he, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    hs, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, lintegral_mul_const' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top),
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt hpow hx',
    show p - 3 + 1 = p - 2 by ring, neg_div, ← div_neg, neg_sub,
    ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos hx',
    ENNReal.ofReal_rpow_of_pos hx',
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hx'.le _) (sub_pos.mpr hp2).le),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (sub_pos.mpr hp2).le)]
  congr 1
  rw [div_mul_eq_mul_div, ← Real.rpow_add hx', sub_add_cancel]
  ring

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {μ : Measure α} {P : Measure Ω} {f : α → ℝ} {X : Ω → ℝ}

private theorem largeLayer_measurable {β : Type*} [MeasurableSpace β] {t x : β → ℝ}
    (ht : Measurable t) (hx : Measurable x) (p : ℝ) :
    Measurable (fun b => largeLayer p (t b) (x b)) := by
  apply Measurable.ite (measurableSet_lt ht (continuous_abs.measurable.comp hx))
  · fun_prop
  · exact measurable_const

private theorem smallLayer_measurable {β : Type*} [MeasurableSpace β] {t x : β → ℝ}
    (ht : Measurable t) (hx : Measurable x) (p : ℝ) :
    Measurable (fun b => smallLayer p (t b) (x b)) := by
  apply Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hx) ht)
  · fun_prop
  · exact measurable_const

private theorem layer_swap [SFinite μ] (hp : 1 < p) (hp2 : p < 2)
    (hf : Measurable f) :
    (∫⁻ t in Ioi 0, ∫⁻ a, largeLayer p t (f a) + smallLayer p t (f a) ∂μ) =
      ENNReal.ofReal (1 / (p - 1) + 1 / (2 - p)) * ∫⁻ a, ‖f a‖ₑ ^ p ∂μ := by
  have hm : Measurable (Function.uncurry fun t a =>
      largeLayer p t (f a) + smallLayer p t (f a)) :=
    (largeLayer_measurable measurable_fst (hf.comp measurable_snd) p).add
      (smallLayer_measurable measurable_fst (hf.comp measurable_snd) p)
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro a
  have hm' : Measurable (fun t => largeLayer p t (f a)) :=
    largeLayer_measurable measurable_id measurable_const p
  rw [lintegral_add_left hm',
    largeLayer_integral hp, smallLayer_integral hp hp2, ← add_mul,
    ENNReal.ofReal_add (div_nonneg zero_le_one (sub_pos.mpr hp).le)
      (div_nonneg zero_le_one (sub_pos.mpr hp2).le)]

private theorem layer_at_threshold (hf : Measurable f) (p : ℝ) {t : ℝ} (ht : 0 < t)
    (hb : P {ω | t < |X ω|} ≤
      ENNReal.ofReal (4 / t) * (∫⁻ a in {a | t < |f a|}, ‖f a‖ₑ ∂μ) +
      ENNReal.ofReal (4 / t ^ 2) * (∫⁻ a in {a | |f a| ≤ t}, ‖f a‖ₑ ^ (2:ℝ) ∂μ)) :
    P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal 4 * ∫⁻ a, largeLayer p t (f a) + smallLayer p t (f a) ∂μ := by
  have hs : MeasurableSet {a | t < |f a|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hs' : MeasurableSet {a | |f a| ≤ t} :=
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have hlarge : (fun a => largeLayer p t (f a)) = {a | t < |f a|}.indicator
      (fun a => ENNReal.ofReal (t ^ (p - 2)) * ‖f a‖ₑ) := by
    ext a
    simp only [largeLayer, indicator, mem_ofPred_eq]
  have hsmall : (fun a => smallLayer p t (f a)) = {a | |f a| ≤ t}.indicator
      (fun a => ENNReal.ofReal (t ^ (p - 3)) * ‖f a‖ₑ ^ (2:ℝ)) := by
    ext a
    simp only [smallLayer, indicator, mem_ofPred_eq]
  have hpow₁ : ENNReal.ofReal (4 / t) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal 4 * ENNReal.ofReal (t ^ (p - 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      show p - 2 = p - 1 - 1 by ring, Real.rpow_sub_one ht.ne' (p - 1)]
    ring_nf
  have hpow₂ : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal 4 * ENNReal.ofReal (t ^ (p - 3)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      show p - 3 = p - 1 - 2 by ring, Real.rpow_sub ht (p - 1) 2, Real.rpow_two]
    ring_nf
  refine (mul_le_mul' hb le_rfl).trans_eq ?_
  rw [lintegral_add_left (largeLayer_measurable measurable_const hf p),
    hlarge, hsmall, lintegral_indicator hs, lintegral_indicator hs',
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    add_mul, mul_add, ← mul_assoc, ← mul_assoc, ← hpow₁, ← hpow₂]
  ac_rfl

/-- A first-moment tail bound above the threshold and a second-moment
bound below it give a p-moment estimate. No finiteness of either p-moment
is assumed. -/
theorem layer_moment [SFinite μ] (hp : 1 < p) (hp2 : p < 2)
    (hX : AEMeasurable X P) (hf : Measurable f)
    (htail : ∀ t : ℝ, 0 < t → P {ω | t < |X ω|} ≤
      ENNReal.ofReal (4 / t) * (∫⁻ a in {a | t < |f a|}, ‖f a‖ₑ ∂μ) +
      ENNReal.ofReal (4 / t ^ 2) * (∫⁻ a in {a | |f a| ≤ t}, ‖f a‖ₑ ^ (2:ℝ) ∂μ)) :
    (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (4 * p / (p - 1) + 4 * p / (2 - p)) * ∫⁻ a, ‖f a‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hn : 0 ≤ᵐ[P] fun ω => |X ω| := Filter.Eventually.of_forall fun _ => abs_nonneg _
  have hm : AEMeasurable (fun ω => |X ω|) P := continuous_abs.measurable.comp_aemeasurable hX
  have he (ω : Ω) : ‖X ω‖ₑ ^ p = ENNReal.ofReal (|X ω| ^ p) := by
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  simp_rw [he]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P hn hm hp0]
  have hle : (∫⁻ t in Ioi 0, P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1))) ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal 4 *
        ∫⁻ a, largeLayer p t (f a) + smallLayer p t (f a) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact layer_at_threshold hf p ht (htail t ht)
  refine (mul_le_mul' le_rfl hle).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, layer_swap hp hp2 hf,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp0.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end LevyIntegration
