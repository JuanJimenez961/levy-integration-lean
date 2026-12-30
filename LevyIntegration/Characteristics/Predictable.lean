module

public import LevyIntegration.Characteristics.Accumulated

@[expose] public section

/-! # The compensator of the vector jump measure -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable {U : ι → MarkField d Ω}
    {φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞}

variable [Fintype ι]

/-- The cumulative integral of a nonnegative test over (0,t]. -/
def accumulatedTest (M : Ω → Measure (ℝ≥0 × (ι → ℝ)))
    (φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞) (z : ℝ≥0 × Ω) :=
  ∫⁻ p in Prod.fst ⁻¹' Ioc 0 z.1, φ ((p.1,z.2),p.2) ∂M z.2

theorem jumpImage_predictable (hu : ∀ i, ξ.RealPredictable (U i)) (h : ξ.PredictableTest φ) :
    Measurable[ξ.F.predictable] (accumulatedTest (fun ω => jumpImage ξ.intensity U ω) φ) := by
  have he := (h.offZero.marked hu).accumulated
  convert he using 1
  funext z
  let S : Set (ℝ≥0 × (ι → ℝ)) := {p | p.2 ≠ 0}
  have hn : MeasurableSet S := (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hi : MeasurableSet (Prod.fst ⁻¹' Ioc 0 z.1 : Set (ℝ≥0 × (ι → ℝ))) :=
    measurable_fst measurableSet_Ioc
  rw [accumulatedTest,jumpImage,← lintegral_indicator hi,
    ← lintegral_indicator hn,lintegral_map (((h.section_measurable z.2).indicator hi).indicator hn)
      (timeVector_measurable hu z.2),← lintegral_indicator (measurable_markTime measurableSet_Ioc)]
  apply lintegral_congr
  intro a
  simp only [S,indicator,mem_preimage,mem_ofPred_eq,mem_Ioc,timeVector,offZero,
    Real.toNNReal_pos,Real.toNNReal_le_iff_le_coe]
  split_ifs <;> rfl

theorem jumpCompensator_predictable (hp : ∀ i, ξ.Predictable (F i)) (h : ξ.PredictableTest φ) :
    Measurable[ξ.F.predictable] (accumulatedTest (ξ.jumpCompensator F) φ) :=
  jumpImage_predictable (fun i => (hp i).jump) h

/-- The compensator is characterized by predictability of cumulative
integrals and equality of expectations on nonnegative predictable tests.
In the sum, a zero jump contributes zero regardless of the test value. -/
def IsJumpCompensator (ξ : Noise d P) (V : ι → ℝ≥0 → Ω → ℝ)
    (M : Ω → Measure (ℝ≥0 × (ι → ℝ))) : Prop :=
  ∀ φ, ξ.PredictableTest φ →
    Measurable[ξ.F.predictable] (accumulatedTest M φ) ∧
    Measurable (fun ω => ∫⁻ p, φ ((p.1,ω),p.2) ∂M ω) ∧
    AEMeasurable (fun ω => ∑' s : ℝ, if 0 < s then
      offZero φ ((s.toNNReal,ω),vectorPath V ω s - leftLim (vectorPath V ω) s) else 0) P ∧
    (∫⁻ ω, ∑' s : ℝ, if 0 < s then
      offZero φ ((s.toNNReal,ω),vectorPath V ω s - leftLim (vectorPath V ω) s) else 0 ∂P) =
      ∫⁻ ω, ∫⁻ p, φ ((p.1,ω),p.2) ∂M ω ∂P

theorem isJumpCompensator_jumpImage (hu : ∀ i, ξ.RealPredictable (U i))
    (hj : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i = sliceValue (ξ.N ω) (U i ω) s) :
    ξ.IsJumpCompensator V (fun ω => jumpImage ξ.intensity U ω) := by
  intro φ h
  have he := (jumpImage_actual hu hj).mono fun _ hω => hω φ h
  refine ⟨jumpImage_predictable hu h,jumpImage_measurable hu h,
    (jumpImage_aemeasurable hu h).congr he,?_⟩
  exact (lintegral_congr_ae he).symm.trans (jumpImage_compensation hu h)

theorem isJumpCompensator_of_jumps (hp : ∀ i, ξ.Predictable (F i))
    (hj : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i = sliceValue (ξ.N ω) (jump (F i) ω) s) :
    ξ.IsJumpCompensator V (ξ.jumpCompensator F) :=
  isJumpCompensator_jumpImage (fun i => (hp i).jump) hj

theorem isJumpCompensator (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.IsJumpCompensator V (ξ.jumpCompensator F) :=
  isJumpCompensator_of_jumps hp (jumpVector_jumps hp hv hr)

theorem MixedBasis.isJumpCompensator {B : ξ.MixedBasis} (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.IsJumpCompensator V (ξ.jumpCompensator F) :=
  isJumpCompensator_of_jumps (fun i => (hv i).predictable) (MixedBasis.vectorPath_jumps hv hr)

end LevyIntegration.Noise
