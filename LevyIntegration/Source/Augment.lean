module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-! # Usual augmentation on the completed sample space -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}

def forget (P : Measure Ω) : NullMeasurableSpace Ω P → Ω := fun ω => ω

theorem forget_preserving (P : Measure Ω) : MeasurePreserving (forget P) P.completion P := by
  have hm : Measurable (forget P) := fun _ h => h.nullMeasurableSet
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  rfl

theorem probability_completion (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion :=
  ⟨measure_univ (μ := P)⟩

def completed (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := eventuallyMeasurableSpace (𝓕 t) (ae P)
  mono' := by
    rintro s t hst A ⟨B,hB,he⟩
    exact ⟨B,𝓕.mono hst _ hB,he⟩
  le' := by
    rintro t A ⟨B,hB,he⟩
    exact ⟨B,𝓕.le t _ hB,he⟩

def augmented (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :=
  (completed 𝓕 P).rightCont

instance augmented_rightContinuous (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    (augmented 𝓕 P).IsRightContinuous := by unfold augmented; infer_instance

instance augmented_complete (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    (augmented 𝓕 P).IsComplete P.completion := by
  constructor
  intro A hA t
  exact (completed 𝓕 P).le_rightCont t _ ⟨∅,@MeasurableSet.empty _ (𝓕 t),(ae_eq_empty (μ := P)).mpr hA⟩

theorem forget_adapted (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (s : ℝ≥0) :
    Measurable[augmented 𝓕 P s,𝓕 s] (forget P) := by
  intro A hA
  exact (completed 𝓕 P).le_rightCont s _ ⟨A,hA,ae_of_all _ fun _ => Iff.rfl⟩

theorem augmented_event (hst : s < t) {A : Set (NullMeasurableSpace Ω P)}
    (ha : MeasurableSet[augmented 𝓕 P s] A) :
    ∃ B : Set Ω, MeasurableSet[𝓕 t] B ∧ A =ᵐ[P.completion] (forget P ⁻¹' B) := by
  have h : augmented 𝓕 P s ≤ completed 𝓕 P t := by
    rw [augmented,Filtration.rightCont_eq]
    exact iInf₂_le t hst
  exact h _ ha

end LevyIntegration.Source
