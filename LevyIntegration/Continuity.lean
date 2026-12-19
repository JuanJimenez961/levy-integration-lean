module

public import LevyIntegration.BasicTheory

@[expose] public section

/-!
# Continuity of the integral in the characteristic

Stopping at level one bounds the expected characteristic by the expectation
of the original mass capped at one. Compensation gives the same bound for
the expected sum of the truncated squares of the stopped jumps. When both
the original mass and the sample sum are below one, every observed jump
survives truncation and the correction in the localized integral is zero.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω} {I : Ω → ℝ}

private def charTotal (ξ : Noise d P) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d

private def atUnit (ξ : Noise d P) (H : Field d Ω) : Field d Ω :=
  (beforeLevel (ξ.characteristic ∘ H) 1).indicator H

private def retainedUnit (ξ : Noise d P) (H : Field d Ω) : MarkField d Ω :=
  fun ω a => χ (jump (atUnit ξ H) ω a)

private theorem charTotal_meas (hH : ξ.Predictable H) : Measurable (charTotal ξ H) :=
  (ξ.measurable_characteristic.comp hH.measurable).lintegral_prod_left'

private theorem integral_limit_meas (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I) :
    AEMeasurable I P := by
  apply hi.2.aemeasurable
  intro n
  have ht := hH.jump.truncate n
  have hs := ht.sample_meas ((hH.finite hi.1).mono fun _ h => (h.2 n).1)
  have hd := (ξ.measurable_drift.comp hH.measurable).stronglyMeasurable.integral_prod_left'
    (μ := base d)
  have hc := (measurable_χ.comp ht.measurable).stronglyMeasurable.integral_prod_right'
    (ν := ξ.intensity)
  exact (hd.measurable.aemeasurable.add hs).sub hc.measurable.aemeasurable

private theorem charTotal_atUnit_le (hH : ξ.Predictable H) (ω : Ω) :
    charTotal ξ (atUnit ξ H) ω ≤ min 1 (charTotal ξ H ω) := by
  let A := ξ.characteristic ∘ H
  let E := {y | (y,ω) ∈ beforeLevel A 1}
  have hm : MeasurableSet E :=
    (measurable_beforeLevel (ξ.measurable_characteristic.comp hH.measurable) 1).preimage
      (measurable_id.prodMk measurable_const)
  have he : charTotal ξ (atUnit ξ H) ω = ∫⁻ y in E, A (y,ω) ∂base d := by
    rw [← lintegral_indicator hm]
    apply lintegral_congr
    intro y
    by_cases hy : (y,ω) ∈ beforeLevel A 1
    · rw [indicator_of_mem (show y ∈ E from hy)]
      unfold atUnit
      rw [indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem (show y ∉ E from hy)]
      unfold atUnit
      rw [indicator_of_notMem hy, ξ.characteristic_zero]
  rw [he]
  exact le_min (by simpa only [Nat.cast_one] using stopped_mass_all A 1 ω)
    (setLIntegral_le_lintegral E _)

private theorem sampled_path_bound (hH : ξ.Predictable H) (ω : Ω) :
    (∫⁻ a, sampled H ω a ∂ξ.intensity) ≤ charTotal ξ H ω := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (sampled H ω) :=
    (measurable_const.min (hH.jump.path ω).eNorm).pow_const _
  rw [intensity, lintegral_prod _ hm.aemeasurable]
  exact lintegral_mono fun _ => le_add_self

private theorem unit_eq {ω : Ω} (h : charTotal ξ H ω < 1) (y : ST d) :
    H (y,ω) = atUnit ξ H (y,ω) :=
  stopped_eq_of_mass_lt (n := 1) (by simpa only [Nat.cast_one, charTotal] using h) y

private theorem real_abs_le_one_iff (z : ℝ) : |z| ≤ 1 ↔ ‖z‖ₑ ≤ 1 := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]

private theorem retainedUnit_square_le (ξ : Noise d P) (H : Field d Ω) (ω : Ω) (a : Mark d) :
    ‖retainedUnit ξ H ω a‖ₑ ^ (2:ℝ) ≤ sampled (atUnit ξ H) ω a := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_min ((real_abs_le_one_iff _).mp (abs_χ_le_one _)) ?_
  unfold retainedUnit χ
  split <;> simp [jump]

/-- Failure of agreement costs at most twice the expected capped mass. -/
private theorem unit_agreement (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ ω ∈ E, charTotal ξ H ω < 1) ∧
      ξ.Agrees H (retainedUnit ξ H) E ∧
      P Eᶜ ≤ 2 * ∫⁻ ω, min 1 (charTotal ξ H ω) ∂P := by
  let U := atUnit ξ H
  let M := fun ω => min 1 (charTotal ξ H ω)
  have hM : Measurable M := measurable_const.min (charTotal_meas hH)
  have hu : ξ.Predictable U := hH.beforeLevel hH ha 1
  have hp : ξ.MarkedPredictable (sampled U) :=
    hu.jump.test_enn (f := fun z => (min 1 ‖z‖ₑ) ^ (2:ℝ)) (by fun_prop)
  let Y := fun ω => ∫⁻ a, sampled U ω a ∂ξ.N ω
  have hY : AEMeasurable Y P := hp.aemeasurable
  let T := hY.mk Y
  have hT : Measurable T := hY.measurable_mk
  have ht : (∫⁻ ω, T ω ∂P) ≤ ∫⁻ ω, M ω ∂P := by
    rw [lintegral_congr_ae hY.ae_eq_mk.symm]
    unfold Y
    rw [ξ.compensation hp]
    exact lintegral_mono fun ω => (sampled_path_bound hu ω).trans (charTotal_atUnit_le hH ω)
  let E := {ω | M ω + T ω < 1}
  have hE : MeasurableSet E := measurableSet_lt (hM.add hT) measurable_const
  have hsmall (ω : Ω) (he : ω ∈ E) : charTotal ξ H ω < 1 := by
    have h : M ω < 1 := lt_of_le_of_lt le_self_add he
    exact (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  refine ⟨E,hE,hsmall,?_,?_⟩
  · filter_upwards [hY.ae_eq_mk, ξ.ae_null_of_lt_one] with ω he hgap
    intro hω
    have hm := hsmall ω hω
    have hy : Y ω < 1 := he.trans_lt (lt_of_le_of_lt le_add_self hω)
    have heq (a : Mark d) : retainedUnit ξ H ω a = χ (H (a.1,ω) * a.2) := by
      rw [unit_eq hm]
      rfl
    have hs : Measurable (sampled U ω) :=
      (measurable_const.min (hu.jump.path ω).eNorm).pow_const _
    constructor
    · filter_upwards [ae_le_lintegral_of_null_of_lt_one hgap hs] with a hb
      have hl : ‖U (a.1,ω)*a.2‖ₑ ≤ 1 := by
        by_contra! hc
        have hlt := hb.trans_lt hy
        simp only [sampled, min_eq_left hc.le, ENNReal.one_rpow, lt_self_iff_false] at hlt
      rw [heq, unit_eq hm]
      exact ite_eq_left ((real_abs_le_one_iff _).mpr hl)
    · have hlt := (sampled_path_bound hH ω).trans_lt hm
      refine ne_top_of_le_ne_top (hlt.trans ENNReal.one_lt_top).ne ?_
      rw [← setLIntegral_one]
      refine le_trans ?_ (setLIntegral_le_lintegral {a | retainedUnit ξ H ω a ≠ H (a.1,ω) * a.2} _)
      apply setLIntegral_mono ((measurable_const.min (hH.jump.path ω).eNorm).pow_const _)
      intro a ha
      have hne : ¬ ‖H (a.1,ω)*a.2‖ₑ ≤ 1 := fun h =>
        ha ((heq a).trans (ite_eq_left ((real_abs_le_one_iff _).mpr h)))
      change (1:ℝ≥0∞) ≤ (min 1 ‖H (a.1,ω)*a.2‖ₑ) ^ (2:ℝ)
      rw [min_eq_left (le_of_not_ge hne), ENNReal.one_rpow]
  · have hb := mul_meas_ge_le_lintegral (μ := P) (hM.add hT) 1
    simp only [one_mul, Pi.add_apply, lintegral_add_left hM] at hb
    rw [two_mul]
    exact le_trans (measure_mono (fun ω hω => show 1 ≤ M ω + T ω from le_of_not_gt hω))
      (hb.trans (add_le_add le_rfl ht))

private theorem unit_localDrift_le {ω : Ω} (hω : charTotal ξ H ω < 1) :
    ‖ξ.localDrift 2 H (retainedUnit ξ H) ω‖ₑ ≤ charTotal ξ H ω := by
  have he (y : ST d) (z : ℝ) : ξ.correction 2 H (retainedUnit ξ H) ω (y,z) = 0 := by
    simp only [correction, retainedUnit, jump, ite_eq_left (show (1:ℝ) ≤ 2 by norm_num),
      unit_eq hω y, sub_self]
  simp only [localDrift, he, integral_zero, add_zero]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun _ => le_self_add)

private theorem sq_difference_le (x y : ℝ) :
    ‖x‖ₑ ^ (2:ℝ) ≤ 2 * (‖x - y‖ₑ ^ (2:ℝ) + ‖y‖ₑ ^ (2:ℝ)) := by
  have h : ‖x‖ₑ ≤ ‖x - y‖ₑ + ‖y‖ₑ := by simpa using eNorm_add_le (x-y) y
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simpa only [show (2:ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow ‖x-y‖ₑ ‖y‖ₑ (show (1:ℝ) ≤ 2 by norm_num)

/-- The stopped second moment is small whenever the expected capped mass is small. -/
private theorem unit_second_moment (ξ : Noise d P) :
    ∃ B : ℝ≥0, ∀ {H : Field d Ω} {I : Ω → ℝ},
      ξ.Predictable H → ξ.IsIntegral H I → ∃ E : Set Ω, MeasurableSet E ∧
        P Eᶜ ≤ 2 * (∫⁻ ω, min 1 (charTotal ξ H ω) ∂P) ∧
        (∫⁻ ω in E, ‖I ω‖ₑ ^ (2:ℝ) ∂P) ≤ B * ∫⁻ ω, min 1 (charTotal ξ H ω) ∂P := by
  obtain ⟨C,hC⟩ := ξ.local_moment 2 (by norm_num) le_rfl
  refine ⟨2*(C+1), ?_⟩
  intro H I hH hi
  obtain ⟨E,hE,hsmall,hagree,hbound⟩ := unit_agreement hH hi.1
  refine ⟨E,hE,hbound,?_⟩
  let M := fun ω => min 1 (charTotal ξ H ω)
  let D := ξ.localDrift 2 H (retainedUnit ξ H)
  have hm : Measurable M := measurable_const.min (charTotal_meas hH)
  have hu : ξ.Predictable (atUnit ξ H) := hH.beforeLevel hH hi.1 1
  have hr : ξ.RealPredictable (retainedUnit ξ H) := hu.jump.realtest measurable_χ
  have hs : (∫⁻ ω in E, ‖I ω - D ω‖ₑ ^ (2:ℝ) ∂P) ≤ C * ∫⁻ ω, M ω ∂P := by
    refine (hC hH hi hr hE hagree).trans (mul_le_mul' le_rfl (lintegral_mono fun ω => ?_))
    exact (lintegral_mono (retainedUnit_square_le ξ H ω)).trans
      ((sampled_path_bound hu ω).trans (charTotal_atUnit_le hH ω))
  calc
    _ ≤ ∫⁻ ω in E, 2 * (‖I ω - D ω‖ₑ ^ (2:ℝ) + M ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with ω hω
      have hl := hsmall ω hω
      refine (sq_difference_le _ (D ω)).trans (mul_le_mul' le_rfl (add_le_add le_rfl ?_))
      unfold M
      rw [min_eq_right hl.le]
      exact (ENNReal.rpow_le_rpow (unit_localDrift_le hl) (by norm_num : (0:ℝ) ≤ 2)).trans
        (ENNReal.rpow_le_self_of_le_one hl.le (by norm_num))
    _ ≤ 2 * (C * (∫⁻ ω, M ω ∂P) + ∫⁻ ω, M ω ∂P) := by
      rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞), lintegral_add_right _ hm]
      exact mul_le_mul' le_rfl (add_le_add hs (setLIntegral_le_lintegral E M))
    _ = _ := by
      rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat, ENNReal.coe_one,
        mul_assoc, add_mul, one_mul]

/-- A probability bound depending only on the capped characteristic.
No expected moment of the unstopped integrand is assumed. -/
theorem probability_le_capped_characteristic (ξ : Noise d P) :
    ∃ B : ℝ≥0, ∀ {H : Field d Ω} {I : Ω → ℝ},
      ξ.Predictable H → ξ.IsIntegral H I → ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      P {ω | ε ≤ ‖I ω‖ₑ} ≤ (2 + (B : ℝ≥0∞) / ε ^ (2:ℝ)) *
        ∫⁻ ω, min 1 (∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d) ∂P := by
  obtain ⟨B,hB⟩ := unit_second_moment ξ
  refine ⟨B,?_⟩
  intro H I hH hi ε hε htop
  obtain ⟨E,hE,hc,hm⟩ := hB hH hi
  have hε' := (ENNReal.rpow_pos_of_nonneg hε (by norm_num : (0:ℝ) ≤ 2)).ne'
  have ht := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 2) htop
  have ht2 := meas_ge_le_lintegral_div
    (((integral_limit_meas hH hi).eNorm.pow_const (2:ℝ)).restrict (s := E)) hε' ht
  rw [Measure.restrict_apply' hE] at ht2
  rw [add_mul, ← ENNReal.mul_div_right_comm]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add hc (ht2.trans (ENNReal.div_le_div_right hm _))))
  intro ω hω
  by_cases h : ω ∈ E
  · exact Or.inr ⟨ENNReal.rpow_le_rpow hω (by norm_num), h⟩
  · exact Or.inl h

/-- Almost sure convergence of the total characteristics to zero implies
convergence of the corresponding stochastic integrals in probability. -/
theorem tendsto_of_characteristic (ξ : Noise d P) {F : ℕ → Field d Ω} {I : ℕ → Ω → ℝ}
    (hp : ∀ j, ξ.Predictable (F j)) (hi : ∀ j, ξ.IsIntegral (F j) (I j))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun j => ∫⁻ y, ξ.characteristic (F j (y,ω)) ∂base d)
      atTop (𝓝 0)) : TendstoInMeasure P I atTop (fun _ => 0) := by
  let _ := ξ.isProbability
  let M := fun j ω => min 1 (charTotal ξ (F j) ω)
  have hlim : Tendsto (fun j => ∫⁻ ω, M j ω ∂P) atTop (𝓝 0) := by
    suffices h : Tendsto (fun j => ∫⁻ ω, M j ω ∂P) atTop
        (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) by simpa using h
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun j => measurable_const.min (charTotal_meas (hp j)))
      (fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
    filter_upwards [ht] with ω hω
    simpa only [M, charTotal, min_eq_right (show (0:ℝ≥0∞) ≤ 1 from zero_le)] using
      (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω
  obtain ⟨B,hB⟩ := ξ.probability_le_capped_characteristic
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε ht
  have hC : 2 + (B : ℝ≥0∞) / ε ^ (2:ℝ) ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨by norm_num, ENNReal.div_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_pos_of_nonneg hε (by norm_num : (0:ℝ) ≤ 2)).ne'⟩
  have h := ENNReal.Tendsto.const_mul hlim (.inr hC)
  rw [mul_zero] at h
  simp only [sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun j => hB (hp j) (hi j) ε hε ht)

end LevyIntegration.Noise
