module

public import LevyIntegration.Fubini.Operator

@[expose] public section

/-! # Parameterized predictable fields and their integrals -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

/-- Measurable on the ordinary product and, for nonnegative times, on
the product of the parameter sigma field with the predictable and spatial
sigma fields. -/
structure JointPredictable (ξ : Noise d P) (H : α → Field d Ω) : Prop where
  measurable : Measurable (uncurry H)
  predictable : Measurable[ma.prod (ξ.F.predictable.prod (borel (Space d)))]
    (fun q : α × (ℝ≥0 × Ω) × Space d => H q.1 (((q.2.1.1 : ℝ),q.2.2),q.2.1.2))

/-- Parameterized predictable integrands with an additional real mark. -/
structure JointMarked (ξ : Noise d P) (R : α → MarkField d Ω) : Prop where
  measurable : Measurable (uncurry fun a => uncurry (R a))
  predictable : Measurable[ma.prod ((ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ))]
    (fun q : α × ((ℝ≥0 × Ω) × Space d) × ℝ =>
      R q.1 q.2.1.1.2 (((q.2.1.1.1 : ℝ),q.2.1.2),q.2.2))

theorem JointPredictable.section_predictable (hp : ξ.JointPredictable H) (a : α) :
    ξ.Predictable (H a) :=
  ⟨hp.measurable.comp measurable_prodMk_left,hp.predictable.comp measurable_prodMk_left⟩

theorem JointMarked.section_predictable (hp : ξ.JointMarked R) (a : α) :
    ξ.RealPredictable (R a) :=
  ⟨hp.measurable.comp measurable_prodMk_left,hp.predictable.comp measurable_prodMk_left⟩

theorem JointPredictable.smul (hp : ξ.JointPredictable H) (r : ℝ) :
    ξ.JointPredictable (fun a => r • H a) :=
  ⟨measurable_const.mul hp.measurable,measurable_const.mul hp.predictable⟩

theorem JointPredictable.jump (hp : ξ.JointPredictable H) :
    ξ.JointMarked (fun a => LevyIntegration.jump (H a)) := by
  refine ⟨(hp.measurable.comp (measurable_fst.prodMk
    (((measurable_fst.comp measurable_snd).comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd)))).mul
      ((measurable_snd.comp measurable_snd).comp measurable_snd),?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have h := hp.predictable
  rw [← BorelSpace.measurable_eq (α := Space d)] at h ⊢
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  have hm : Measurable (fun q : α × ((ℝ≥0 × Ω) × Space d) × ℝ =>
      H q.1 (((q.2.1.1.1 : ℝ),q.2.1.2),q.2.1.1.2) * q.2.2) :=
    (h.comp (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd
  exact hm

theorem JointMarked.test (hp : ξ.JointMarked R) {f : ℝ → ℝ} (hf : Measurable f) :
    ξ.JointMarked (fun a ω z => f (R a ω z)) :=
  ⟨hf.comp hp.measurable,hf.comp hp.predictable⟩

variable [SFinite ρ]

theorem JointPredictable.integral (hp : ξ.JointPredictable H) :
    ξ.Predictable (fun z => ∫ a, H a z ∂ρ) := by
  refine ⟨hp.measurable.stronglyMeasurable.integral_prod_left'.measurable,?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have h := hp.predictable
  rw [← BorelSpace.measurable_eq (α := Space d)] at h ⊢
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem JointMarked.integral (hp : ξ.JointMarked R) :
    ξ.RealPredictable (fun ω z => ∫ a, R a ω z ∂ρ) := by
  refine ⟨hp.measurable.stronglyMeasurable.integral_prod_left'.measurable,?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have h := hp.predictable
  rw [← BorelSpace.measurable_eq (α := Space d)] at h ⊢
  rw [← BorelSpace.measurable_eq (α := ℝ)] at h ⊢
  exact h.stronglyMeasurable.integral_prod_left'.measurable

end LevyIntegration.Noise
