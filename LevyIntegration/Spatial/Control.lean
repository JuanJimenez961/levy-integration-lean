module

public import LevyIntegration.Spatial.Law

@[expose] public section

/-! # The spatial control measure and its pullback -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

def control (μ : Measure (ℝ × E)) (C : LocalTriplet (ℝ × E)) :=
  μ.withDensity (fun y => C.rate y 1)

instance [SigmaFinite μ] (C : LocalTriplet (ℝ × E)) : SigmaFinite (control μ C) :=
  SigmaFinite.withDensity_of_ne_top' (fun y => C.rate_finite y 1)

abbrev Window (μ : Measure (ℝ × E)) (C : LocalTriplet (ℝ × E)) :=
  {D : Set (ℝ × E) // MeasurableSet D ∧ control μ C D ≠ ∞}

open LocalTriplet

namespace Transport

variable (T : Transport d μ) (C : LocalTriplet (ℝ × E)) {A : Set (ℝ × E)}

def preimage (A : Set (ℝ × E)) := T.domain ∩ T.point ⁻¹' A

theorem measurable_preimage (ha : MeasurableSet A) : MeasurableSet (T.preimage A) :=
  T.measurable.inter (T.point_measurable ha)

theorem control_preimage (ha : MeasurableSet A) :
    (T.triplet C).control (T.preimage A) = control μ C A := by
  rw [LocalTriplet.control_eq,control,withDensity_apply _ (T.measurable_preimage ha),
    withDensity_apply _ ha,← lintegral_indicator (T.measurable_preimage ha),
    ← lintegral_indicator ha]
  apply T.lintegral
  · apply Measurable.indicator _ ha
    change Measurable (uncurry C.rate ∘ fun y => (y,1))
    exact C.rate_measurable.comp (measurable_id.prodMk measurable_const)
  · intro y hy
    by_cases hm : T.point y ∈ A
    · rw [indicator_of_mem (show y ∈ T.preimage A from ⟨hy,hm⟩),indicator_of_mem hm]
      rfl
    rw [indicator_of_notMem (show y ∉ T.preimage A from fun h => hm h.2),indicator_of_notMem hm]
  intro y hy
  exact indicator_of_notMem (show y ∉ T.preimage A from fun h => hy h.1) _

def window (D : Spatial.Window μ C) : (T.triplet C).Window :=
  ⟨T.preimage D.val,T.measurable_preimage D.property.1,
    (T.control_preimage C D.property.1).trans_ne D.property.2⟩

theorem lift_indicator (A : Set (ℝ × E)) :
    T.lift (A.indicator 1) = (T.preimage A).indicator 1 := by
  funext y
  by_cases hm : y ∈ T.domain
  · rw [T.lift_inside hm]
    by_cases h : T.point y ∈ A
    · rw [indicator_of_mem h,indicator_of_mem (show y ∈ T.preimage A from ⟨hm,h⟩)]
      rfl
    rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ T.preimage A from fun q => h q.2)]
  rw [T.lift_outside hm,indicator_of_notMem (show y ∉ T.preimage A from fun q => hm q.1)]

end Transport
end Spatial
end LevyIntegration
