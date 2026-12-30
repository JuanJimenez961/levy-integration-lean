module

public import LevyIntegration.Spatial.Basis

@[expose] public section

/-! # Joint laws of deterministic spatial integrals -/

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
    {f g : ℝ × E → ℝ} {ι : Type*} {F : ι → ℝ × E → ℝ} {U : ι → driver.Samples d → ℝ}

def lift (f : ℝ × E → ℝ) := T.domain.indicator (f ∘ T.point)

theorem lift_measurable (hf : Measurable f) : Measurable (T.lift f) :=
  (hf.comp T.point_measurable).indicator T.measurable

theorem lift_inside {y : ST d} (hy : y ∈ T.domain) : T.lift f y = f (T.point y) :=
  indicator_of_mem hy _

theorem lift_outside {y : ST d} (hy : y ∉ T.domain) : T.lift f y = 0 :=
  indicator_of_notMem hy _

theorem pull_deterministic (f : ℝ × E → ℝ) :
    T.pull (Ω := driver.Samples d) (f ∘ Prod.fst) = deterministic (T.lift f) := by
  funext q
  exact T.pull_apply _ q.1 q.2

theorem deterministic_criterion (hf : Measurable f) :
    (∃ I, T.IsIntegral C (f ∘ Prod.fst) I) ↔ (∫⁻ y, C.rate y (f y) ∂μ) ≠ ∞ := by
  rw [T.integral_criterion C (hf.comp (point_predictable _))]
  exact ⟨fun h => h.exists.choose_spec,fun h => ae_of_all _ fun _ => h⟩

theorem exponent_measurable (hf : Measurable f) :
    Measurable (fun y => C.exponent y (f y)) := by
  change Measurable (uncurry C.exponent ∘ fun y => (y,f y))
  exact C.exponent_measurable.comp (measurable_id.prodMk hf)

theorem charFun (hi : T.IsIntegral C (f ∘ Prod.fst) I) (hf : Measurable f) (u : ℝ) :
    MeasureTheory.charFun ((driver.probabilityMeasure d).map I) u =
      Complex.exp (∫ y, C.exponent y (u*f y) ∂μ) := by
  have hh := hi.2
  rw [pull_deterministic] at hh
  rw [(T.triplet C).integrated_charFun hh (T.lift_measurable hf)]
  refine congrArg Complex.exp (T.integral (exponent_measurable C (measurable_const.mul hf))
    (fun y hy => ?_) (fun y hy => ?_))
  · rw [T.lift_inside hy]; rfl
  simp [T.lift_outside hy]

theorem charFun_pi [Fintype ι] (h : ∀ i, T.IsIntegral C (F i ∘ Prod.fst) (U i))
    (hf : ∀ i, Measurable (F i)) (a : EuclideanSpace ℝ ι) :
    MeasureTheory.charFun ((driver.probabilityMeasure d).map
      (fun ω => WithLp.toLp 2 (U · ω))) a =
      Complex.exp (∫ y, C.exponent y (∑ i, a i * F i y) ∂μ) := by
  have hh i := (h i).2
  simp only [pull_deterministic] at hh
  rw [(T.triplet C).integrated_charFun_pi hh (fun i => T.lift_measurable (hf i))]
  apply congrArg Complex.exp
  apply T.integral
  · exact exponent_measurable C (by fun_prop)
  · intro y hy
    simp only [T.lift_inside hy]
    rfl
  intro y hy
  simp [T.lift_outside hy]

theorem independently_scattered (h : ∀ i, T.IsIntegral C (F i ∘ Prod.fst) (U i))
    (hf : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ᵐ y ∂μ, F i y = 0 ∨ F j y = 0) :
    iIndepFun U (driver.probabilityMeasure d) := by
  have hh i := (h i).2
  simp only [pull_deterministic] at hh
  refine (T.triplet C).independently_scattered hh (fun i => T.lift_measurable (hf i))
    (fun i j hij => ?_)
  have hp : ∀ᵐ y ∂(base d).restrict T.domain, F i (T.point y) = 0 ∨ F j (T.point y) = 0 :=
    T.preserving.quasiMeasurePreserving.ae (hd i j hij)
  filter_upwards [(ae_restrict_iff' T.measurable).mp hp] with y hy
  by_cases hm : y ∈ T.domain
  · simpa only [T.lift_inside hm] using hy hm
  exact Or.inl (T.lift_outside hm)

end Transport
end Spatial
end LevyIntegration
