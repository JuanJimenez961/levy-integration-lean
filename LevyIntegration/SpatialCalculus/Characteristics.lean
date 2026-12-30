module

public import LevyIntegration.SpatialCalculus.Covariance
public import LevyIntegration.Kernel.Characteristics

@[expose] public section

/-! # Semimartingale characteristics on the original space -/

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

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

open GaussianWhite Ito
variable {κ : Kernel ℝ E}
variable {ι : Type*} [Fintype ι] {F : ι → Integrand E Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem Represents.compensator_formula (h : T.Represents B C p)
    (hf : ∀ i, Measurable[predictableSpace ξ E] (F i))
    {φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞} (hφ : ξ.PredictableTest φ) (ω : Ω) :
    (∫⁻ q, φ ((q.1,ω),q.2) ∂B.compensator (fun i => T.pull (F i)) ω) =
      ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω)*z)
        ∂C.jumps.measure (p (y,ω)) ∂μ := by
  rw [KernelModel.compensator_formula _ (fun i => T.pull_predictable (hf i)) hφ]
  apply T.lintegral
  · have hp : Measurable (fun y => p (y,ω)) :=
      (predictableSpace_iff.mp h.predictable).1.comp measurable_prodMk_right
    have hm : Measurable (fun q : (ℝ × E) × ℝ =>
        offZero φ ((q.1.1.toNNReal,ω),fun i => F i (q.1,ω)*q.2)) := by
      apply (hφ.offZero.section_measurable ω).comp
        (f := fun q : (ℝ × E) × ℝ => (q.1.1.toNNReal,fun i => F i (q.1,ω)*q.2))
      refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
      exact (((predictableSpace_iff.mp (hf i)).1.comp measurable_prodMk_right).comp
        measurable_fst).mul measurable_snd
    exact hm.lintegral_kernel_prod_right' (κ := C.jumps.measure.comap _ hp)
  · intro y hy
    simp only [T.pull_inside _ hy]
    apply h.marks y hy ω (fun z => offZero φ ((y.1.toNNReal,ω),fun i => F i (T.point y,ω)*z))
    · exact (hφ.offZero.section_measurable ω).comp
        (measurable_const.prodMk (Measurable.of_eval fun i => measurable_const.mul measurable_id))
    simp only [mul_zero]
    exact offZero_zero _ _ _
  intro y hy
  simp only [T.pull_outside _ hy,zero_mul]
  simp only [show (fun _ : ι => (0:ℝ)) = 0 from rfl,offZero_zero,lintegral_zero]

/-- Coordinatewise truncation at one. The compensator maps a single mark to
the entire vector of weighted jumps and drops the zero vector. -/
theorem Represents.characteristics (h : T.Represents B C p)
    (hf : ∀ i, Measurable[predictableSpace ξ E] (F i))
    (hv : ∀ i, B.IsProcess (T.pull (F i)) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∃ M, ξ.HasCharacteristics V (fun i => Transport.driftProcess μ C p (F i))
        (fun i j => covariance μ C p (F i) (F j)) M ∧
      ∀ φ, ξ.PredictableTest φ → ∀ ω,
        (∫⁻ q, φ ((q.1,ω),q.2) ∂M ω) =
          ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω)*z)
            ∂C.jumps.measure (p (y,ω)) ∂μ := by
  refine ⟨_,?_,fun _ hφ => h.compensator_formula hf hφ⟩
  have hm i := (predictableSpace_iff.mp (hf i)).1
  simpa only [Function.comp_def,fun i => h.driftProcess (hm i),
    fun i j => h.bracket (hm i) (hm j)] using KernelModel.characteristics hv hr

end Transport
end Spatial
end LevyIntegration
