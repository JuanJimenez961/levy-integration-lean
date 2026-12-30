module

public import LevyIntegration.Variance.Centering
public import LevyIntegration.LocalMoment
public import LevyIntegration.PowerIntegral

@[expose] public section

/-! # Power moments and the choice of compensation for jump noise -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

def momentRate (ξ : Noise d P) (q : ℝ) : ℝ≥0∞ := ∫⁻ z, ‖z‖ₑ ^ q ∂ξ.ν

/-- For q ≥ 1 the drift removes the mean of the large marks. For q < 1
the jumps are summed without compensation. These choices match `adjust`. -/
structure MomentAssumptions (ξ : Noise d P) (q : ℝ) : Prop where
  pos : 0 < q
  le_two : q ≤ 2
  finite : ξ.momentRate q ≠ ∞
  drift : ξ.b = -(∫ z, adjust q z z ∂ξ.ν)

theorem MomentAssumptions.of_centered (hq : 1 ≤ q) (hq' : q ≤ 2)
    (hf : ξ.momentRate q ≠ ∞) (hb : ξ.b = -(∫ z in {z : ℝ | 1 < |z|}, z ∂ξ.ν)) :
    ξ.MomentAssumptions q := by
  refine ⟨zero_lt_one.trans_le hq,hq',hf,?_⟩
  have hs : MeasurableSet {z : ℝ | 1 < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hb,← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : |z| ≤ 1
  · simp [adjust,hq,indicator,χ,hz,not_lt.mpr hz]
  simp [adjust,hq,indicator,χ,hz,lt_of_not_ge hz]

theorem MomentAssumptions.of_uncompensated (hq : 0 < q) (hq' : q < 1)
    (hf : ξ.momentRate q ≠ ∞) (hb : ξ.b = ∫ z, χ z ∂ξ.ν) :
    ξ.MomentAssumptions q :=
  ⟨hq,by linarith,hf,by simp only [adjust,ite_eq_right hq'.not_ge,zero_sub,integral_neg,neg_neg,hb]⟩

theorem White.momentAssumptions (hw : ξ.White) : ξ.MomentAssumptions 2 :=
  .of_centered (by norm_num) le_rfl hw.finite hw.centered

theorem mark_power (ξ : Noise d P) (hq : 0 < q) (x : ℝ) :
    (∫⁻ z, ‖x*z‖ₑ ^ q ∂ξ.ν) = ξ.momentRate q * ‖x‖ₑ ^ q := by
  simp_rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top),mul_comm]
  rfl

theorem MomentAssumptions.adjust_integrable (h : ξ.MomentAssumptions q) (x : ℝ) :
    Integrable (fun z => adjust q (x*z) (x*z)) ξ.ν := by
  have hm : Measurable (fun z : ℝ => x*z) := measurable_const.mul measurable_id
  have hf : (∫⁻ z, ‖x*z‖ₑ ^ q ∂ξ.ν) ≠ ∞ := by
    rw [ξ.mark_power h.pos]
    exact ENNReal.mul_ne_top h.finite (ENNReal.rpow_ne_top_of_nonneg h.pos.le eNorm_ne_top)
  exact (tendsto_adjust h.pos hm hm hf (by simp)).1

theorem MomentAssumptions.drift_eq (h : ξ.MomentAssumptions q) (x : ℝ) :
    ξ.drift x = -(∫ z, adjust q (x*z) (x*z) ∂ξ.ν) := by
  have hi : Integrable (fun z => adjust q z z) ξ.ν := by
    simpa only [one_mul] using h.adjust_integrable 1
  have he : (∫ z, χ (x*z) - x*χ z ∂ξ.ν) =
      x * (∫ z, adjust q z z ∂ξ.ν) - ∫ z, adjust q (x*z) (x*z) ∂ξ.ν := by
    rw [← integral_const_mul,← integral_sub (hi.const_mul x) (h.adjust_integrable x)]
    apply integral_congr_ae
    filter_upwards with z
    unfold adjust
    split <;> ring
  rw [Noise.drift,h.drift,he]
  ring

theorem MomentAssumptions.localDrift_zero (h : ξ.MomentAssumptions q) (H : Field d Ω) (ω : Ω) :
    ξ.localDrift q H (jump H) ω = 0 := by
  simp only [localDrift,h.drift_eq,adjust,correction,jump,neg_add_cancel,integral_zero]

theorem MomentAssumptions.characteristic_le (h : ξ.MomentAssumptions q) (x : ℝ) :
    ξ.characteristic x ≤ 2 * (ξ.momentRate q * ‖x‖ₑ ^ q) := by
  rw [← ξ.mark_power h.pos,characteristic,h.drift_eq,eNorm_neg,two_mul]
  refine add_le_add ((eNorm_integral_le_lintegral_eNorm _).trans ?_) ?_
  · apply lintegral_mono
    intro z
    simp only [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h.pos.le]
    exact ENNReal.ofReal_le_ofReal (abs_adjust_self h.pos _)
  exact lintegral_mono fun z =>
    (ENNReal.rpow_le_rpow_of_exponent_ge (min_le_left _ _) h.le_two).trans
      (ENNReal.rpow_le_rpow (min_le_right _ _) h.pos.le)

def powerDensity (q : ℝ) (H : Field d Ω) (z : ST d × Ω) : ℝ≥0∞ :=
  ‖H z‖ₑ ^ q

def pathPower (q : ℝ) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, powerDensity q H (y,ω) ∂base d

def fieldPower (q : ℝ) (H : Field d Ω) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, pathPower q H ω ∂P

theorem jump_power_path (hp : ξ.Predictable H) (hq : 0 < q) (ω : Ω) :
    (∫⁻ a, ‖jump H ω a‖ₑ ^ q ∂ξ.intensity) = ξ.momentRate q * pathPower q H ω := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (fun y => H (y,ω)) := hp.measurable.comp measurable_prodMk_right
  rw [intensity,lintegral_prod _ ((hp.jump.path ω).eNorm.pow_const q).aemeasurable]
  change _ = _ * ∫⁻ y, ‖H (y,ω)‖ₑ ^ q ∂base d
  rw [← lintegral_const_mul _ (hm.eNorm.pow_const q)]
  exact lintegral_congr fun y => ξ.mark_power hq (H (y,ω))

theorem jump_power (hp : ξ.Predictable H) (hq : 0 < q) :
    (∫⁻ ω, ∫⁻ a, ‖jump H ω a‖ₑ ^ q ∂ξ.intensity ∂P) = ξ.momentRate q * fieldPower q H P := by
  have hm : Measurable (fun z : Ω × ST d => H (z.2,z.1)) := hp.measurable.comp measurable_swap
  have hu : Measurable (pathPower q H) := (hm.eNorm.pow_const q).lintegral_prod_right'
  rw [fieldPower,← lintegral_const_mul _ hu]
  exact lintegral_congr (jump_power_path hp hq)

theorem MomentAssumptions.admissible (h : ξ.MomentAssumptions q) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathPower q H ω ≠ ∞) : ξ.admissible H := by
  filter_upwards [he] with ω hω
  have hm : Measurable (fun y => H (y,ω)) := hp.measurable.comp measurable_prodMk_right
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show (2:ℝ≥0∞) ≠ ∞ by norm_num)
    (ENNReal.mul_ne_top h.finite hω)) ?_
  change _ ≤ 2 * (ξ.momentRate q * ∫⁻ y, ‖H (y,ω)‖ₑ ^ q ∂base d)
  rw [← lintegral_const_mul _ (hm.eNorm.pow_const q),← lintegral_const_mul _
    (show Measurable (fun y => ξ.momentRate q * ‖H (y,ω)‖ₑ ^ q) from
      measurable_const.mul (hm.eNorm.pow_const q))]
  exact lintegral_mono fun y => h.characteristic_le (H (y,ω))

theorem MomentAssumptions.estimate (h : ξ.MomentAssumptions q) :
    ∃ C : ℝ≥0, ∀ {H : Field d Ω} {I : Ω → ℝ}, ξ.Predictable H → ξ.IsIntegral H I →
      (∫⁻ ω, ‖I ω‖ₑ ^ q ∂P) ≤ C * ξ.momentRate q * fieldPower q H P := by
  obtain ⟨C,hC⟩ := ξ.local_moment q h.pos h.le_two
  refine ⟨C,?_⟩
  intro H I hp hi
  have ha : ξ.Agrees H (jump H) univ := by
    filter_upwards with ω
    intro _
    exact ⟨ae_of_all _ fun _ => rfl,by simp [jump]⟩
  have he := hC hp hi hp.jump MeasurableSet.univ ha
  simpa only [Measure.restrict_univ,h.localDrift_zero,sub_zero,jump_power hp h.pos,mul_assoc]
    using he

end LevyIntegration.Noise
