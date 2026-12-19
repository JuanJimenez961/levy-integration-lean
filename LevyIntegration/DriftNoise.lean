module

public import LevyIntegration.Extension
public import LevyIntegration.SquareClock

@[expose] public section

/-!
# Estimating the jump part independently of the drift

A jump characteristic below one ensures a small chance of any large jump.
After stopping on that scale, the square moment estimate applies to all
remaining jumps. The total variation of the drift can be arbitrarily large.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω} {I : Ω → ℝ}

/-- Integral of the truncated second moment. -/
def jumpMass (ξ : Noise d P) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d

theorem jumpMass_meas (hH : ξ.Predictable H) : Measurable (ξ.jumpMass H) := by
  let _ := ξ.sigmaFinite
  exact ((measurable_scaledMoment ξ.ν 2).comp hH.measurable).lintegral_prod_left'

private def atUnit (ξ : Noise d P) (H : Field d Ω) : Field d Ω :=
  (throughLevel (scaledMoment ξ.ν 2 ∘ H) 1).indicator H

private def retainedUnit (ξ : Noise d P) (H : Field d Ω) : MarkField d Ω :=
  fun ω a => χ (jump (atUnit ξ H) ω a)

theorem scaled_sq_at_zero (ν : Measure ℝ) : scaledMoment ν 2 0 = 0 := by
  simp [scaledMoment, ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2 by norm_num)]

private theorem jumpMass_atUnit_le (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ∀ᵐ ω ∂P, ξ.jumpMass (atUnit ξ H) ω ≤ min 1 (ξ.jumpMass H ω) := by
  let _ := ξ.sigmaFinite
  filter_upwards [ha] with ω hao
  have hf : ξ.jumpMass H ω ≠ ∞ :=
    ne_top_of_le_ne_top hao (lintegral_mono fun _ => le_add_self)
  let A := scaledMoment ξ.ν 2 ∘ H
  let E := {y | (y,ω) ∈ throughLevel A 1}
  have hm : MeasurableSet E :=
    (measurable_throughLevel ((measurable_scaledMoment ξ.ν 2).comp hH.measurable) 1).preimage
      (measurable_id.prodMk measurable_const)
  have he : ξ.jumpMass (atUnit ξ H) ω = ∫⁻ y in E, A (y,ω) ∂base d := by
    rw [← lintegral_indicator hm]
    apply lintegral_congr
    intro y
    by_cases hy : (y,ω) ∈ throughLevel A 1
    · rw [indicator_of_mem (show y ∈ E from hy)]
      unfold atUnit
      rw [indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem (show y ∉ E from hy)]
      unfold atUnit
      rw [indicator_of_notMem hy, scaled_sq_at_zero]
  rw [he]
  exact le_min (by have h := stopped_square_mass hf 1; rw [Nat.cast_one] at h; exact h)
    (setLIntegral_le_lintegral E _)

private theorem sampled_path (hH : ξ.Predictable H) (ω : Ω) :
    (∫⁻ a, sampled H ω a ∂ξ.intensity) = ξ.jumpMass H ω := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (sampled H ω) :=
    (measurable_const.min (hH.jump.path ω).eNorm).pow_const _
  rw [intensity, lintegral_prod _ hm.aemeasurable]
  rfl

private theorem unit_eq {ω : Ω} (h : ξ.jumpMass H ω < 1) (y : ST d) :
    H (y,ω) = atUnit ξ H (y,ω) := by
  refine (indicator_of_mem ?_ H).symm
  change past (scaledMoment ξ.ν 2 ∘ H) y.1 ω < (↑(1:ℕ) : ℝ≥0∞)
  rw [Nat.cast_one]
  exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) h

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
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ ω ∈ E, ξ.jumpMass H ω < 1) ∧
      ξ.Agrees H (retainedUnit ξ H) E ∧
      P Eᶜ ≤ 2 * ∫⁻ ω, min 1 (ξ.jumpMass H ω) ∂P := by
  let U := atUnit ξ H
  let M := fun ω => min 1 (ξ.jumpMass H ω)
  have hM : Measurable M := measurable_const.min (jumpMass_meas hH)
  have hu : ξ.Predictable U := hH.throughSquare hH 1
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
    apply lintegral_mono_ae
    filter_upwards [jumpMass_atUnit_le hH ha] with ω hω using (sampled_path hu ω).trans_le hω
  let E := {ω | M ω + T ω < 1}
  have hE : MeasurableSet E := measurableSet_lt (hM.add hT) measurable_const
  have hsmall (ω : Ω) (he : ω ∈ E) : ξ.jumpMass H ω < 1 := by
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
    · have hlt := (sampled_path hH ω).trans_lt hm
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

private theorem unit_localDrift {ω : Ω} (hω : ξ.jumpMass H ω < 1) :
    ξ.localDrift 2 H (retainedUnit ξ H) ω = ∫ y, ξ.drift (H (y,ω)) ∂base d := by
  have he (y : ST d) (z : ℝ) : ξ.correction 2 H (retainedUnit ξ H) ω (y,z) = 0 := by
    simp only [correction, retainedUnit, jump, ite_eq_left (show (1:ℝ) ≤ 2 by norm_num),
      unit_eq hω y, sub_self]
  simp only [localDrift, he, integral_zero, add_zero]


/-- If the drift integral is at least two, either the whole integral
has size at least one or the jump part has size at least one. -/
theorem drift_tail (ξ : Noise d P) :
    ∃ C : ℝ≥0, ∀ {H : Field d Ω} {I : Ω → ℝ}, ξ.Predictable H → ξ.IsIntegral H I →
      P {ω | (2:ℝ≥0∞) ≤ ‖∫ y, ξ.drift (H (y,ω)) ∂base d‖ₑ} ≤
        (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) + (C : ℝ≥0∞) * ∫⁻ ω, min 1 (ξ.jumpMass H ω) ∂P := by
  obtain ⟨C,hC⟩ := ξ.local_moment 2 (by norm_num) le_rfl
  refine ⟨C+2, ?_⟩
  intro H I hH hi
  obtain ⟨E,hE,hsmall,hagree,hbound⟩ := unit_agreement hH hi.1
  let M := fun ω => min 1 (ξ.jumpMass H ω)
  let D := ξ.localDrift 2 H (retainedUnit ξ H)
  have hu : ξ.Predictable (atUnit ξ H) := hH.throughSquare hH 1
  have hr : ξ.RealPredictable (retainedUnit ξ H) := hu.jump.realtest measurable_χ
  have hs : (∫⁻ ω in E, ‖I ω - D ω‖ₑ ^ (2:ℝ) ∂P) ≤ C * ∫⁻ ω, M ω ∂P := by
    refine (hC hH hi hr hE hagree).trans (mul_le_mul' le_rfl (lintegral_mono_ae ?_))
    filter_upwards [jumpMass_atUnit_le hH hi.1] with ω hω
    exact (lintegral_mono (retainedUnit_square_le ξ H ω)).trans
      ((sampled_path hu ω).trans_le hω)
  let Y := fun ω => ‖I ω - ∫ y, ξ.drift (H (y,ω)) ∂base d‖ₑ ^ (2:ℝ)
  have hY : AEMeasurable Y P :=
    ((hi.2.aemeasurable (approx_meas hH hi.1)).sub
      (ξ.measurable_drift.comp hH.measurable).stronglyMeasurable.integral_prod_left'.measurable.aemeasurable).eNorm.pow_const _
  have hYb : P ({ω | 1 ≤ Y ω} ∩ E) ≤ C * ∫⁻ ω, M ω ∂P := by
    rw [← Measure.restrict_apply' hE]
    have ht := mul_meas_ge_le_lintegral₀ (μ := P.restrict E) hY.restrict 1
    rw [one_mul] at ht
    refine ht.trans (le_trans ?_ hs)
    exact lintegral_mono_ae ((ae_restrict_mem hE).mono fun ω hw => by
      unfold Y D
      rw [unit_localDrift (hsmall ω hw)])
  have hI : P {ω | 1 ≤ min 1 ‖I ω‖ₑ} ≤ ∫⁻ ω, min 1 ‖I ω‖ₑ ∂P := by
    have ht := mul_meas_ge_le_lintegral₀ (μ := P) (f := fun ω => min 1 ‖I ω‖ₑ)
      (aemeasurable_const.min (hi.2.aemeasurable (approx_meas hH hi.1)).eNorm) 1
    simpa only [one_mul] using ht
  rw [ENNReal.coe_add, ENNReal.coe_ofNat, add_mul]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add hI ((measure_union_le _ _).trans (add_le_add hYb hbound))))
  intro ω hω
  by_cases h : 1 ≤ ‖I ω‖ₑ
  · exact Or.inl (le_min le_rfl h)
  by_cases he : ω ∈ E
  · refine Or.inr (Or.inl ⟨?_,he⟩)
    apply ENNReal.one_le_rpow _ (by norm_num)
    by_contra! he'
    have h' := ENNReal.add_lt_add (lt_of_not_ge h) he'
    rw [one_add_one_eq_two] at h'
    have hb := eNorm_sub_le (a := I ω) (b := I ω - ∫ y, ξ.drift (H (y,ω)) ∂base d)
    rw [sub_sub_cancel] at hb
    exact h'.not_ge (le_trans hω hb)
  · exact Or.inr (Or.inr he)

end LevyIntegration.Noise
