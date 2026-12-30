module

public import LevyIntegration.Gaussian.Agreement
public import LevyIntegration.Process.Clock

@[expose] public section

/-! # Localization by the cumulative Lévy characteristic -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open ProbabilityTheory

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ}

/-- First time the total variation of the drift and the truncated second
jump moment together exceed the predictable budget. -/
def characteristicTime (ξ : Noise d P) (H : Field d Ω) :=
  budgetTime (ξ.characteristic ∘ H)

theorem past_characteristic (ξ : Noise d P) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) :
    past (ξ.characteristic ∘ H) t ω = ξ.mass (upTo t H) ω := by
  unfold past window mass
  rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
  have ht : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), s ≠ (t:ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with y hy hp
  by_cases h : y.1 < (t:ℝ)
  · simp [upTo,indicator,h,h.le,show 0 < y.1 from hp]
  · simp [upTo,indicator,h,show ¬ y.1 ≤ (t:ℝ) from fun hl => h (hl.lt_of_ne hy),
      characteristic_zero]

theorem le_characteristicTime (ξ : Noise d P) (H : Field d Ω) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    ↑t ≤ ξ.characteristicTime H n ω ↔ ξ.mass (upTo t H) ω ≤ n := by
  rw [characteristicTime,le_budgetTime,past_characteristic]

theorem Predictable.characteristicTime (hp : ξ.Predictable H) (n : ℕ) :
    IsStoppingTime ξ.F (ξ.characteristicTime H n) :=
  budgetTime_stopping hp.measurable_past n

theorem LocallyAdmissible.characteristicTime (ha : ξ.LocallyAdmissible H)
    (hp : ξ.Predictable H) :
    IsLocalizingSequence ξ.F (ξ.characteristicTime H) P := by
  apply budgetTime_localizing hp.measurable_past
  intro t
  simp only [past_characteristic]
  exact ha t

theorem mass_upTo_le (ξ : Noise d P) (H : Field d Ω) (ω : Ω) (t : ℝ≥0) :
    ξ.mass (upTo t H) ω ≤ ξ.mass H ω := by
  rw [← past_characteristic]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem mass_stopAt_le (ξ : Noise d P) (H : Field d Ω) (ω : Ω) (n : ℕ) :
    ξ.mass (stopAt (ξ.characteristicTime H n) H) ω ≤ n := by
  let F := ξ.characteristic ∘ H
  have hm : MeasurableSet {y : ST d | past F y.1 ω ≤ n} :=
    measurableSet_le ((past_mono_time F ω).measurable.comp measurable_fst) measurable_const
  refine le_trans ?_ (GaussianWhite.mass_through_le F ω n)
  rw [← lintegral_indicator hm]
  refine lintegral_mono fun y => ?_
  unfold stopAt
  rw [indicator_apply]
  split
  · next h =>
    have he := (le_budgetTime F n ω _).mp h.2
    rw [Real.coe_toNNReal _ h.1.le] at he
    rw [indicator_of_mem (show y ∈ {y : ST d | past F y.1 ω ≤ n} from he)]
    exact le_rfl
  · rw [characteristic_zero]
    exact bot_le

theorem admissible_stopped (ξ : Noise d P) (H : Field d Ω) (n : ℕ) :
    ξ.admissible (stopAt (ξ.characteristicTime H n) H) :=
  ae_of_all _ fun ω => ne_top_of_le_ne_top (by simp) (ξ.mass_stopAt_le H ω n)

end LevyIntegration.Noise
