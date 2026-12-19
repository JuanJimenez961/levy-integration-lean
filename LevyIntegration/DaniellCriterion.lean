module

public import LevyIntegration.Necessity

@[expose] public section

/-! # The two integrability conditions and independence of the simple approximation -/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {n : ℕ} {D : Set (ST d)}


namespace Noise
variable {I : Ω → ℝ}

/-- For this Lévy basis the criterion consists of absolute integrability
of the transformed drift and integrability of the capped jump squares. -/
theorem daniell_criterion (hH : ξ.Predictable H) :
    ξ.DaniellIntegrable H ↔
    ∀ᵐ ω ∂P, (∫⁻ y, ‖ξ.drift (H (y,ω))‖ₑ ∂base d) ≠ ∞ ∧
      (∫⁻ y, ∫⁻ z, (min 1 ‖H (y,ω)*z‖ₑ) ^ (2:ℝ) ∂ξ.ν ∂base d) ≠ ∞ := by
  rw [daniell_integrable_iff hH]
  unfold admissible characteristic scaledMoment
  apply eventually_congr
  filter_upwards with ω
  have hm : Measurable (fun y => ‖ξ.drift (H (y,ω))‖ₑ) :=
    (ξ.measurable_drift.comp (hH.measurable.comp measurable_prodMk_right)).eNorm
  rw [lintegral_add_left hm, ENNReal.add_ne_top]

theorem DaniellIntegrable.exists_extension (hi : ξ.DaniellIntegrable H)
    (hH : ξ.Predictable H) : ∃ I, ξ.Extension H I :=
  extension_exists hH (hi.admissible hH)

/-- Every approximating sequence gives the same limit in probability.
The simple values here are sums of the values of the Lévy basis. -/
theorem Extension.tendsto (hi : ξ.Extension H I) (hH : ξ.Predictable H)
    {S : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hS : ∀ j, ξ.SimpleValue (S j) (K j))
    (hm : Tendsto (fun j => ξ.outerMean (H - S j)) atTop (𝓝 0)) :
    TendstoInMeasure P K atTop I := by
  let _ := ξ.isProbability
  have h := (extension_iff_integral hH).mp hi
  have hp := fun j => hH.sub (simple_value_iff.mp (hS j)).1.1
  have hj := fun j => ξ.linear hH (simple_value_iff.mp (hS j)).1.1 h
    (simple_value_iff.mp (hS j)).2
  have hmeas : ∀ j, AEMeasurable (I - K j) P := by
    intro j
    obtain ⟨Y,hY,h'⟩ := integral_exists_measurable (hp j) (hj j).1
    exact hY.congr (tendstoInMeasure_ae_unique h'.2 (hj j).2)
  have ht : TendstoInMeasure P (fun j => I - K j) atTop (fun _ => 0) := by
    apply in_measure_of_mean hmeas
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => zero_le) (fun j => ?_)
    rw [outerMean_eq (hp j)]
    exact ξ.integral_dominated_mean _ _ (hp j) (hj j).1 (fun _ => le_rfl) (hj j)
  rw [tendstoInMeasure_iff_norm] at ht ⊢
  intro ε hε
  simpa only [Pi.sub_apply, sub_zero, norm_sub_rev (I _) (K _ _)] using ht ε hε

end Noise

end LevyIntegration
