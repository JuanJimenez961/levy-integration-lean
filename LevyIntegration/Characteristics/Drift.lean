module

public import LevyIntegration.Characteristics.Predictable
public import LevyIntegration.Characteristics.Small
public import LevyIntegration.Calculus.FirstOrder

@[expose] public section

/-! # Predictability of drift and continuous bracket, including exceptional paths -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem Predictable.accumulated_test (hp : ξ.Predictable H)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hz : g 0 = 0) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω =>
      ∫⁻ y, g (Noise.upTo z.1 H (y,z.2)) ∂base d) := by
  have he (t : ℝ≥0) (ω : Ω) : (∫⁻ y, g (Noise.upTo t H (y,ω)) ∂base d) =
      ∫⁻ y in Prod.fst ⁻¹' Ioc 0 (t:ℝ), g (H (y,ω)) ∂base d := by
    rw [← lintegral_indicator (measurable_fst measurableSet_Ioc)]
    apply lintegral_congr
    intro y
    simp only [Noise.upTo,indicator,mem_ofPred_eq,mem_preimage,mem_Ioc]
    split <;> simp [hz]
  simp_rw [he]
  apply predictable_cumulative (A := fun ω y => g (H (y,ω))) (base_time_null d)
  intro t
  simp_rw [← he]
  have hm := hg.comp (hp.measurable_upTo t)
  let : MeasurableSpace Ω := ξ.F t
  exact hm.lintegral_prod_left'

/-- The Bochner integral is zero on a non-integrable section. We use the
predictable integrated norm to check this case before subtracting parts. -/
theorem Predictable.accumulated_value (hp : ξ.Predictable H) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω =>
      ∫ y, Noise.upTo z.1 H (y,z.2) ∂base d) := by
  have he := hp.accumulated_test (g := fun x => ‖x‖ₑ) measurable_id.eNorm (by simp)
  have hu := hp.accumulated_test ENNReal.measurable_ofReal (by simp)
  have hv := hp.accumulated_test (g := fun x => ENNReal.ofReal (-x))
    measurable_neg.ennreal_ofReal (by simp)
  have hm : Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω =>
      if (∫⁻ y, ‖Noise.upTo z.1 H (y,z.2)‖ₑ ∂base d) < ∞ then
        (∫⁻ y, ENNReal.ofReal (Noise.upTo z.1 H (y,z.2)) ∂base d).toReal -
        (∫⁻ y, ENNReal.ofReal (-Noise.upTo z.1 H (y,z.2)) ∂base d).toReal else 0) :=
    Measurable.ite (measurableSet_lt he (measurable_const (a := ∞)))
      (hu.ennreal_toReal.sub hv.ennreal_toReal) measurable_const
  convert hm using 1
  funext z
  by_cases hi : Integrable (fun y => Noise.upTo z.1 H (y,z.2)) (base d)
  · rw [ite_eq_left (hasFiniteIntegral_iff_eNorm.mp hi.2)]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  · have hn : ¬ (∫⁻ y, ‖Noise.upTo z.1 H (y,z.2)‖ₑ ∂base d) < ∞ :=
      fun h => hi ⟨((hp.upTo z.1).measurable.comp measurable_prodMk_right).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr h⟩
    rw [ite_eq_right hn,integral_undef hi]

theorem driftPart_predictable (hp : ξ.Predictable H) :
    Measurable[ξ.F.predictable] (uncurry (ξ.driftPart H)) := by
  convert (hp.comp ξ.measurable_drift).accumulated_value using 1
  funext z
  apply integral_congr_ae
  filter_upwards with y
  simp only [upTo,indicator,comp_apply,mem_ofPred_eq]
  split <;> simp [drift,χ]

theorem GaussianWhite.bracket_predictable (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    Measurable[ξ.F.predictable] (uncurry (bracket H G)) := by
  convert (hp.mul hg).accumulated_value using 1
  funext z
  apply integral_congr_ae
  filter_upwards with y
  simp only [upTo,indicator,Pi.mul_apply,mem_ofPred_eq]
  split <;> simp

end LevyIntegration.Noise
