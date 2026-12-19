module

public import LevyIntegration.Centered
public import LevyIntegration.SmallPower

@[expose] public section

/-! # Predictable real integrands and their cutoffs -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}

theorem measurable_above (n : ℕ) : Measurable (above n) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    measurable_id measurable_const

theorem eventually_above (x : ℝ) : ∀ᶠ j : ℕ in atTop, above j x = x := by
  by_cases h : x = 0
  · simp [h, above]
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (abs_pos.mpr h))] with j hj
  exact ite_eq_left hj

theorem above_le (j : ℕ) (x : ℝ) : ‖above j x‖ₑ ≤ ‖x‖ₑ := by
  unfold above
  split <;> simp

theorem Noise.RealPredictable.path (hR : ξ.RealPredictable R) (ω : Ω) :
    Measurable (R ω) := hR.measurable.comp measurable_prodMk_left

theorem Noise.RealPredictable.test_enn (hR : ξ.RealPredictable R)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ξ.MarkedPredictable (fun ω a => f (R ω a)) :=
  hf.comp hR.predictable

theorem Noise.RealPredictable.realtest (hR : ξ.RealPredictable R)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ξ.RealPredictable (fun ω a => f (R ω a)) :=
  ⟨hf.comp hR.measurable, hf.comp hR.predictable⟩

theorem Noise.RealPredictable.difference {Q : MarkField d Ω}
    (hR : ξ.RealPredictable R) (hQ : ξ.RealPredictable Q) :
    ξ.RealPredictable (fun ω a => R ω a - Q ω a) :=
  ⟨hR.measurable.sub hQ.measurable, hR.predictable.sub hQ.predictable⟩

def jump (H : Field d Ω) : MarkField d Ω := fun ω a => H (a.1,ω)*a.2

theorem Noise.Predictable.jump (hH : ξ.Predictable H) :
    ξ.RealPredictable (LevyIntegration.jump H) := by
  refine ⟨(hH.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
      measurable_fst)).mul (measurable_snd.comp measurable_snd), ?_⟩
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  exact (hH.predictable.comp measurable_fst).mul measurable_snd

def retain (R : MarkField d Ω) (j : ℕ) : MarkField d Ω := fun ω a => above j (R ω a)

theorem Noise.RealPredictable.truncate (hR : ξ.RealPredictable R) (j : ℕ) :
    ξ.RealPredictable (retain R j) := hR.realtest (measurable_above j)

theorem Noise.RealPredictable.sample_meas (hR : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω)) :
    AEMeasurable (fun ω => ∫ a, R ω a ∂ξ.N ω) P := by
  have h₁ := hR.test_enn (f := ENNReal.ofReal) (by fun_prop)
  have h₂ := hR.test_enn (f := fun x => ENNReal.ofReal (-x)) (by fun_prop)
  refine (h₁.aemeasurable.ennreal_toReal.sub h₂.aemeasurable.ennreal_toReal).congr ?_
  filter_upwards [hf] with ω hω using
    (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω).symm

theorem Noise.RealPredictable.integrable_sample (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω) := by
  have h := hR.test_enn (f := fun x => ‖x‖ₑ) (by fun_prop)
  rw [← ξ.compensation h] at hf
  filter_upwards [ae_lt_top' h.aemeasurable hf] with ω hω
  exact ⟨(hR.path ω).aestronglyMeasurable, by rw [hasFiniteIntegral_def]; exact hω⟩

theorem Noise.RealPredictable.finite_path (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, (∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity) ≠ ∞ := by
  exact (ae_lt_top (hR.measurable.eNorm.pow_const p).lintegral_prod_right' hf).mono
    fun _ h => h.ne

theorem Noise.RealPredictable.integrable_path (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (R ω) ξ.intensity := by
  filter_upwards [ae_lt_top hR.measurable.eNorm.lintegral_prod_right' hf] with ω hω
  exact ⟨(hR.path ω).aestronglyMeasurable, by rw [hasFiniteIntegral_def]; exact hω⟩

end LevyIntegration
