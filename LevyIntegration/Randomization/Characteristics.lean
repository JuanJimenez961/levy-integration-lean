module

public import LevyIntegration.Randomization.Predictable
public import LevyIntegration.Kernel.Characteristics

@[expose] public section

/-! # Drift, continuous bracket and compensator in terms of the supplied measures -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {p : ST d × Ω → α} {H : Field d Ω}

namespace LocalTriplet
open GaussianWhite

variable (C : LocalTriplet α) (W : ξ.GaussianWhite) (hν : ξ.ν = reference)
    (hp : Measurable[ξ.predictableSpace] p)
    {ι : Type*} [Fintype ι] {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem compensator_formula (hf : ∀ i, ξ.Predictable (F i))
    {φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞} (h : ξ.PredictableTest φ) (ω : Ω) :
    (∫⁻ q, φ ((q.1,ω),q.2) ∂(C.predictableModel W hν hp).compensator F ω) =
      ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω) * z)
        ∂C.jumps.measure (p (y,ω)) ∂base d := by
  rw [KernelModel.compensator_formula _ hf h,hν]
  refine lintegral_congr fun y => ?_
  have hm : Measurable (fun z : ℝ =>
      offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω)*z)) :=
    (h.offZero.section_measurable ω).comp
      (measurable_const.prodMk (Measurable.of_eval fun i => measurable_const.mul measurable_id))
  apply C.jumps.sample_lintegral (p (y,ω)) hm
  simp only [mul_zero]
  exact offZero_zero _ _ _

/-- No independence assumption is made on the predictable parameter p. -/
theorem predictable_characteristics
    (hv : ∀ i, (C.predictableModel W hν hp).IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∃ M, ξ.HasCharacteristics V
        (fun i t ω => ∫ y, C.corrected (p (y,ω)) (upTo t (F i) (y,ω)) ∂base d)
        (fun i j => bracket ((C.σ ∘ p)*F i) ((C.σ ∘ p)*F j)) M ∧
      ∀ φ, ξ.PredictableTest φ → ∀ ω,
        (∫⁻ q, φ ((q.1,ω),q.2) ∂M ω) =
          ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω)*z)
            ∂C.jumps.measure (p (y,ω)) ∂base d := by
  refine ⟨(C.predictableModel W hν hp).compensator F,?_,
    fun _ h => C.compensator_formula W hν hp (fun i => (hv i).predictable) h⟩
  simp only [← C.predictable_corrected W hν hp]
  exact KernelModel.characteristics hv hr

end LocalTriplet
end LevyIntegration
