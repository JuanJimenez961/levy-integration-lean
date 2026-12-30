module

public import LevyIntegration.Characteristics.Image

@[expose] public section

/-! # Compensation of actual vector jumps

Testing uses the predictable σ-algebra in time and outcome and Borel
measurability in the jump vector. The nonnegative test may be unbounded.
The transformed intensity is restricted to nonzero vectors.
-/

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

omit [Fintype ι] in
theorem PredictableTest.marked (h : ξ.PredictableTest φ)
    (hu : ∀ i, ξ.RealPredictable (U i)) :
    ξ.MarkedPredictable (fun ω a =>
      φ (((markTime a).toNNReal,ω),fun i => U i ω a)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  let : MeasurableSpace (Space d) := borel (Space d)
  let : MeasurableSpace ℝ := borel ℝ
  unfold MarkedPredictable
  simp only [markTime,Real.toNNReal_coe]
  exact Measurable.comp h (measurable_fst.fst.prodMk (Measurable.of_eval fun i => (hu i).predictable))

theorem jumpImage_compensation (hu : ∀ i, ξ.RealPredictable (U i)) (h : ξ.PredictableTest φ) :
    (∫⁻ ω, ∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage (ξ.N ω) U ω ∂P) =
      ∫⁻ ω, ∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage ξ.intensity U ω ∂P := by
  simp_rw [lintegral_jumpImage hu h]
  exact ξ.compensation (h.offZero.marked hu)

theorem jumpImage_aemeasurable (hu : ∀ i, ξ.RealPredictable (U i)) (h : ξ.PredictableTest φ) :
    AEMeasurable (fun ω => ∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage (ξ.N ω) U ω) P := by
  simp_rw [lintegral_jumpImage hu h]
  exact (h.offZero.marked hu).aemeasurable

theorem jumpImage_measurable (hu : ∀ i, ξ.RealPredictable (U i)) (h : ξ.PredictableTest φ) :
    Measurable (fun ω => ∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage ξ.intensity U ω) := by
  simp_rw [lintegral_jumpImage hu h]
  exact (h.offZero.marked hu).measurable_intensity

theorem jumpImage_formula (hu : ∀ i, ξ.RealPredictable (U i)) (h : ξ.PredictableTest φ) (ω : Ω) :
    (∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage ξ.intensity U ω) =
      ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => U i ω (y,z)) ∂ξ.ν ∂base d := by
  let _ := ξ.sigmaFinite
  rw [lintegral_jumpImage hu h]
  exact lintegral_prod _ ((h.offZero.section_measurable ω).comp
    (timeVector_measurable hu ω)).aemeasurable

theorem jumpMeasure_aemeasurable (hp : ∀ i, ξ.Predictable (F i)) (h : ξ.PredictableTest φ) :
    AEMeasurable (fun ω => ∫⁻ p, φ ((p.1,ω),p.2) ∂ξ.jumpMeasure F ω) P :=
  jumpImage_aemeasurable (fun i => (hp i).jump) h

theorem jumpCompensator_measurable (hp : ∀ i, ξ.Predictable (F i)) (h : ξ.PredictableTest φ) :
    Measurable (fun ω => ∫⁻ p, φ ((p.1,ω),p.2) ∂ξ.jumpCompensator F ω) :=
  jumpImage_measurable (fun i => (hp i).jump) h

theorem jumpCompensator_formula (hp : ∀ i, ξ.Predictable (F i)) (h : ξ.PredictableTest φ) (ω : Ω) :
    (∫⁻ p, φ ((p.1,ω),p.2) ∂ξ.jumpCompensator F ω) =
      ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω) * z) ∂ξ.ν ∂base d :=
  jumpImage_formula (fun i => (hp i).jump) h ω

/-- Compensation for all predictable tests, even when both expectations
are infinite. No Gaussian–jump independence assumption is used. -/
theorem jumpMeasure_compensation (hp : ∀ i, ξ.Predictable (F i)) (h : ξ.PredictableTest φ) :
    (∫⁻ ω, ∫⁻ p, φ ((p.1,ω),p.2) ∂ξ.jumpMeasure F ω ∂P) =
      ∫⁻ ω, ∫⁻ p, φ ((p.1,ω),p.2) ∂ξ.jumpCompensator F ω ∂P :=
  jumpImage_compensation (fun i => (hp i).jump) h

/-- The integral of a test against the jump image counts precisely
nonzero jumps of the vector process at positive times. -/
theorem jumpImage_actual (hu : ∀ i, ξ.RealPredictable (U i))
    (hj : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i = sliceValue (ξ.N ω) (U i ω) s) :
    ∀ᵐ ω ∂P, ∀ φ, ξ.PredictableTest φ →
      (∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage (ξ.N ω) U ω) =
        ∑' s : ℝ, if 0 < s then
          offZero φ ((s.toNNReal,ω),vectorPath V ω s - leftLim (vectorPath V ω) s) else 0 := by
  filter_upwards [ξ.ae_simpleSample,hj] with ω hs hω
  intro φ h
  let g (s : ℝ) (v : ι → ℝ) := offZero φ ((s.toNNReal,ω),v)
  rw [lintegral_jumpImage hu h]
  refine (hs.lintegral_slices (fun i => U i ω) g (fun _ => offZero_zero _ _ _)).trans ?_
  apply tsum_congr
  intro s
  by_cases hpos : 0 < s
  · have he : vectorPath V ω s - leftLim (vectorPath V ω) s =
        (fun i => sliceValue (ξ.N ω) (U i ω) s) := funext (hω s hpos)
    rw [ite_eq_left hpos,he]
  · have hn : s ∉ markTime '' {a | ξ.N ω {a} ≠ 0} := by
      rintro ⟨a,ha,rfl⟩
      exact hpos (hs.positive a ha)
    have he : (fun i => sliceValue (ξ.N ω) (U i ω) s) = 0 := by
      funext i
      simp [sliceValue,Measure.restrict_eq_zero.mpr (hs.slice_null hn)]
    rw [ite_eq_right hpos,he]
    exact offZero_zero _ _ _

theorem jumpMeasure_actual (hp : ∀ i, ξ.Predictable (F i))
    (hj : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i = sliceValue (ξ.N ω) (jump (F i) ω) s) :
    ∀ᵐ ω ∂P, ∀ φ, ξ.PredictableTest φ →
      (∫⁻ p, φ ((p.1,ω),p.2) ∂ξ.jumpMeasure F ω) =
        ∑' s : ℝ, if 0 < s then
          offZero φ ((s.toNNReal,ω),vectorPath V ω s - leftLim (vectorPath V ω) s) else 0 :=
  jumpImage_actual (fun i => (hp i).jump) hj

theorem actual_compensation (hp : ∀ i, ξ.Predictable (F i))
    (hj : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i = sliceValue (ξ.N ω) (jump (F i) ω) s)
    (h : ξ.PredictableTest φ) :
    (∫⁻ ω, ∑' s : ℝ, if 0 < s then
      offZero φ ((s.toNNReal,ω),vectorPath V ω s - leftLim (vectorPath V ω) s) else 0 ∂P) =
      ∫⁻ ω, ∫⁻ y, ∫⁻ z,
        offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω) * z) ∂ξ.ν ∂base d ∂P := by
  simp_rw [← jumpCompensator_formula hp h]
  rw [← jumpMeasure_compensation hp h]
  exact lintegral_congr_ae ((jumpMeasure_actual hp hj).mono fun _ hω => (hω φ h).symm)

end LevyIntegration.Noise
