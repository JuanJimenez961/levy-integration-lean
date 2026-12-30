module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Fractional moments of a capped tail bound -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.MaximalInequality

variable {p : ℝ}

private theorem power_mass (hp : p < 1) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal t ^ (-p)) = ENNReal.ofReal (1 / (1-p)) := by
  have h : -1 < -p := by linarith
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) h).1
  have he : (∫ t in Ioc (0:ℝ) 1, t ^ (-p)) = 1 / (1-p) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl h),
      Real.one_rpow,Real.zero_rpow (show -p+1 ≠ 0 by linarith),sub_zero,neg_add_eq_sub]
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
      ENNReal.ofReal_rpow_of_pos ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
    Real.rpow_nonneg ht.1.le _

private theorem volume_le (a : ℝ≥0∞) :
    volume.restrict (Ioi (0:ℝ)) {t | ENNReal.ofReal t ≤ a} ≤ a := by
  by_cases ha : a = ∞
  · rw [ha]; exact le_top
  rw [Measure.restrict_apply (measurableSet_le (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal) measurable_const)]
  refine (measure_mono (t := Ioc 0 a.toReal) ?_).trans ?_
  · exact fun _ ht => ⟨ht.2,(ENNReal.ofReal_le_iff_le_toReal ha).mp ht.1⟩
  rw [Real.volume_Ioc,sub_zero,ENNReal.ofReal_toReal ha]

/-- The inner integral after applying the layer cake formula twice. -/
theorem cap_integral (hp : 0 < p) (hp' : p < 1) (a : ℝ≥0∞) :
    (∫⁻ u in Ioi (0:ℝ), min 1 (a / ENNReal.ofReal u ^ p⁻¹)) ≤
      a ^ p * ENNReal.ofReal (1/(1-p)) := by
  let f (u : ℝ) := min 1 (a / ENNReal.ofReal u ^ p⁻¹)
  have hf : Measurable f := by unfold f; fun_prop
  rw [lintegral_eq_lintegral_measure_ofReal_le _ hf.aemeasurable,← power_mass hp',
    ← lintegral_const_mul _ ((show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal).pow_const _)]
  have hs : Ioc (0:ℝ) 1 = Iic 1 ∩ Ioi 0 := by ext; simp [and_comm]
  rw [hs,← Measure.restrict_restrict measurableSet_Iic,← lintegral_indicator measurableSet_Iic]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  by_cases h : t ≤ 1
  · rw [indicator_of_mem (show t ∈ Iic (1:ℝ) from h)]
    have he : a ^ p * ENNReal.ofReal t ^ (-p) = (a / ENNReal.ofReal t) ^ p := by
      rw [ENNReal.div_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_neg, div_eq_mul_inv]
    rw [he]
    refine le_trans ?_ (volume_le _)
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro hx
    have hd : ENNReal.ofReal t ≤ a / ENNReal.ofReal u ^ p⁻¹ :=
      (le_min_iff.mp (show ENNReal.ofReal t ≤ f u from hx)).2
    have hx' := (ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hu) (by positivity)).ne')
      (.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))).mp hd
    exact (ENNReal.rpow_inv_le_iff hp).mp
      ((ENNReal.le_div_iff_mul_le (.inl ht'.ne') (.inl ENNReal.ofReal_ne_top)).mpr
        ((mul_comm _ _).trans_le hx'))
  rw [indicator_of_notMem (show t ∉ Iic (1:ℝ) from h)]
  have he : {u | ENNReal.ofReal t ≤ f u} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro u hu
    have hv := (show ENNReal.ofReal t ≤ f u from hu).trans (min_le_left _ _)
    exact h (by simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).mp hv)
  rw [he,measure_empty]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U A : Ω → ℝ≥0∞} {K : ℝ≥0∞}

/-- A fractional-moment estimate from a stopped first-moment comparison.
The right hand side is allowed to be infinite. -/
theorem fractional_bound [SFinite P] (hp : 0 < p) (hp' : p < 1)
    (hu : AEMeasurable U P) (ha : Measurable A)
    (h : ∀ c : ℝ≥0∞, 0 < c → c ≠ ∞ → c * P {ω | c ≤ U ω ∧ A ω ≤ c} ≤
      K * ∫⁻ ω, min c (A ω) ∂P) :
    (∫⁻ ω, U ω ^ p ∂P) ≤
      (1 + K * ENNReal.ofReal (1/(1-p))) * ∫⁻ ω, A ω ^ p ∂P := by
  let f (u : ℝ) (ω : Ω) := min 1 (A ω / ENNReal.ofReal u ^ p⁻¹)
  have hf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have htail (c : ℝ≥0∞) (hc : 0 < c) (hc' : c ≠ ∞) :
      P {ω | c ≤ U ω} ≤ P {ω | c ≤ A ω} + K * ∫⁻ ω, min 1 (A ω / c) ∂P := by
    have hsub : {ω | c ≤ U ω} ⊆ {ω | c ≤ A ω} ∪ {ω | c ≤ U ω ∧ A ω ≤ c} :=
      fun ω hw => or_iff_not_imp_left.mpr (fun h' => ⟨hw,le_of_not_ge h'⟩)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ?_))
    apply (ENNReal.mul_le_mul_iff_right hc.ne' hc').mp
    rw [mul_comm c (K * _),mul_assoc,← lintegral_mul_const' _ _ hc']
    refine (h c hc hc').trans (mul_le_mul' le_rfl (lintegral_mono fun ω => ?_))
    rcases le_total (A ω / c) 1 with hv|hv
    · rw [min_eq_right hv, ENNReal.div_mul_cancel hc.ne' hc']
      exact min_le_right _ _
    rw [min_eq_left hv,one_mul]
    exact min_le_left _ _
  have hi : (∫⁻ u in Ioi (0:ℝ), ∫⁻ ω, f u ω ∂P) ≤
      (∫⁻ ω, A ω ^ p ∂P) * ENNReal.ofReal (1/(1-p)) := by
    rw [lintegral_lintegral_swap hf.aemeasurable,← lintegral_mul_const _ (ha.pow_const p)]
    exact lintegral_mono fun ω => cap_integral hp hp' (A ω)
  have hm : Measurable (fun u => ∫⁻ ω, f u ω ∂P) := hf.lintegral_prod_right'
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), P {ω | ENNReal.ofReal u ≤ U ω ^ p} :=
      lintegral_eq_lintegral_measure_ofReal_le P (hu.pow_const _)
    _ ≤ ∫⁻ u in Ioi (0:ℝ), P {ω | ENNReal.ofReal u ≤ A ω ^ p} + K * ∫⁻ ω, f u ω ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
      have ht := htail (ENNReal.ofReal u ^ p⁻¹)
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hu') (by positivity))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      simpa only [ENNReal.rpow_inv_le_iff hp] using ht
    _ = (∫⁻ ω, A ω ^ p ∂P) + K * ∫⁻ u in Ioi (0:ℝ), ∫⁻ ω, f u ω ∂P := by
      erw [lintegral_add_right _ (measurable_const.mul hm),lintegral_const_mul _ hm,
        ← lintegral_eq_lintegral_measure_ofReal_le P (ha.aemeasurable.pow_const _)]
    _ ≤ _ := by
      refine (add_le_add le_rfl (mul_le_mul' le_rfl hi)).trans_eq ?_
      rw [add_mul,one_mul,mul_assoc,mul_comm (ENNReal.ofReal _) _]

end LevyIntegration.MaximalInequality
