module

public import LevyIntegration.Spatial.Control

@[expose] public section

/-! # Independently scattered values on general finite-control sets -/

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

open LocalTriplet

namespace Transport

variable (T : Transport d μ) (C : LocalTriplet (ℝ × E))
    {H G : Integrand E (driver.Samples d)} {I : driver.Samples d → ℝ}
    {X : ℝ≥0 → driver.Samples d → ℝ}

variable {ι : Type*}

def value (D : Spatial.Window μ C) : driver.Samples d → ℝ :=
  (T.triplet C).value (T.window C D)

theorem value_integral (D : Spatial.Window μ C) :
    T.IsIntegral C (D.val.indicator 1 ∘ Prod.fst) (T.value C D) := by
  refine ⟨(measurable_one.indicator D.property.1).comp (point_predictable _),?_⟩
  rw [pull_deterministic,lift_indicator]
  exact (T.triplet C).integral (T.window C D)

theorem levy_khintchine (D : Spatial.Window μ C) (u : ℝ) :
    MeasureTheory.charFun ((driver.probabilityMeasure d).map (T.value C D)) u =
      Complex.exp (∫ y in D.val, C.exponent y u ∂μ) := by
  rw [T.charFun C (T.value_integral C D) (measurable_one.indicator D.property.1),
    ← integral_indicator D.property.1]
  refine congrArg Complex.exp (integral_congr_ae (ae_of_all _ fun y => ?_))
  by_cases hy : y ∈ D.val <;> simp [hy]

theorem disjoint_windows {A : ι → Spatial.Window μ C}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) :
    Pairwise fun i j => Disjoint (T.window C (A i)).val (T.window C (A j)).val :=
  fun _ _ hij => (Disjoint.preimage T.point (hd hij)).mono inter_subset_right inter_subset_right

theorem value_independent {A : ι → Spatial.Window μ C}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) :
    iIndepFun (fun i => T.value C (A i)) (driver.probabilityMeasure d) :=
  (T.triplet C).value_independent (A := fun i => T.window C (A i)) (T.disjoint_windows C hd)

theorem countably_additive_ae {A : ℕ → Spatial.Window μ C} {D : Spatial.Window μ C}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) (he : D.val = ⋃ i, (A i).val) :
    ∀ᵐ ω ∂driver.probabilityMeasure d,
      Tendsto (fun n => ∑ i ∈ Finset.range n, T.value C (A i) ω) atTop (𝓝 (T.value C D ω)) := by
  refine (T.triplet C).countably_additive_ae (D := T.window C D) (A := fun i => T.window C (A i))
    (T.disjoint_windows C hd) ?_
  simp only [window,preimage,he,preimage_iUnion,inter_iUnion]

end Transport
end Spatial
end LevyIntegration
