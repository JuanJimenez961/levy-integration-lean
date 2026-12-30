module

public import LevyIntegration.Rules.Laws
public import LevyIntegration.Projection.Product

@[expose] public section

/-! # Events of equality for a whole space-time sample -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

theorem section_measurable (ξ : Noise d P) {p : ST d → Ω → Prop}
    (hp : MeasurableSet {z : ST d × Ω | p z.1 z.2}) : MeasurableSet {ω | ∀ y, p y ω} := by
  let _ := ξ.complete
  let _ := ξ.isProbability
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure ξ.F
  exact (Projection.forall_section (μ := P) hp).measurable_of_complete

theorem Extension.path_locality (hi : D.Extension H I) (hj : D.Extension G J)
    (hd : D.OrderContinuousOnSimple) (hl : D.Local) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    ∀ᵐ ω ∂P, (∀ y, H (y,ω) = G (y,ω)) → I ω = J ω := by
  have hm : MeasurableSet {ω | ∀ y, H (y,ω) = G (y,ω)} :=
    section_measurable ξ (measurableSet_eq_fun hp.measurable hg.measurable)
  exact (ae_restrict_iff' hm).mp (hi.locality hj hd hl hp hg hm (fun _ h => h))

/-- Uniform control by the probability of the exceptional samples. -/
theorem Local.mean_le (hl : D.Local) {A : Set Ω} (ha : MeasurableSet A)
    (hz : ∀ ω ∈ A, ∀ y, H (y,ω) = 0) : D.mean H ≤ P Aᶜ := by
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I =>
    iSup_le fun hi => ?_
  have h := hl S hs I hi A ha (fun ω hω y => by
    simpa only [hz ω hω y,abs_zero,abs_nonpos_iff] using hb (y,ω))
  calc
    _ ≤ ∫⁻ ω, Aᶜ.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [(ae_restrict_iff' ha).mp h] with ω hω
      by_cases hw : ω ∈ A
      · simp [hw,hω hw]
      rw [indicator_of_mem (mem_compl hw)]
      exact min_le_left _ _
    _ = _ := by simp [lintegral_indicator ha.compl]

theorem Local.eventually_zero (hl : D.Local) (hf : ∀ n, ξ.Predictable (F n))
    (hz : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ y, F n (y,ω) = 0) :
    Tendsto (fun n => D.mean (F n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let A n := {ω | ∀ y, F n (y,ω) = 0}
  have ha n : MeasurableSet (A n) := section_measurable ξ
    (measurableSet_eq_fun (hf n).measurable measurable_const)
  have ht : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0) := by
    have hu n : (∫⁻ ω, (A n)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P) = P (A n)ᶜ := by
      simp [lintegral_indicator (ha n).compl]
    simp_rw [← hu]
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => measurable_const.indicator (ha n).compl)
      (fun _ => ae_of_all _ fun _ => indicator_le_self _ _ _)
      (by simp) ?_
    filter_upwards [hz] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn =>
      (indicator_of_notMem (notMem_compl_iff.mpr (show ω ∈ A n from hn)) _).symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun n => hl.mean_le (ha n) (fun _ h => h))

end SimpleRule
end LevyIntegration.Noise
