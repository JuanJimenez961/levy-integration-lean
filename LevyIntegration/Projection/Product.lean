module

public import LevyIntegration.Projection.Analytic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

@[expose] public section

/-! # Measurable projection over an arbitrary probability space

The sample space does not require any topology or countable generation.
One measurable subset of the product only needs a countable collection
of sample events. Encode these events by a single Borel-valued variable.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Projection

variable {E Ω : Type*} [e : MeasurableSpace E] [m : MeasurableSpace Ω]

@[instance_reducible] private def encoded (E Ω : Type*) [MeasurableSpace E] [MeasurableSpace Ω] :
    MeasurableSpace (E × Ω) where
  MeasurableSet' S := ∃ (f : Ω → Seq) (A : Set (E × Seq)),
    Measurable f ∧ MeasurableSet A ∧ ∀ x ω, (x,ω) ∈ S ↔ (x,f ω) ∈ A
  measurableSet_empty := ⟨0,∅,measurable_const,MeasurableSet.empty,by simp⟩
  measurableSet_compl S h := by
    obtain ⟨f,A,hf,ha,he⟩ := h
    exact ⟨f,Aᶜ,hf,ha.compl,fun x ω => not_congr (he x ω)⟩
  measurableSet_iUnion S h := by
    choose f A hf ha he using h
    let g : Ω → Seq := fun ω i => f i.unpair.1 ω i.unpair.2
    let read := fun n (z : E × Seq) => (z.1,fun k => z.2 (Nat.pair n k))
    have hg : Measurable g := Measurable.of_eval fun i =>
      (measurable_pi_apply i.unpair.2).comp (hf i.unpair.1)
    have hr n : Measurable (read n) := measurable_fst.prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)
    refine ⟨g,⋃ n, read n ⁻¹' A n,hg,MeasurableSet.iUnion fun n => hr n (ha n),?_⟩
    intro x ω
    simp only [mem_iUnion,mem_preimage,he]
    refine exists_congr fun n => ?_
    have he' : read n (x,g ω) = (x,f n ω) := by
      simp [read,g,Nat.unpair_pair]
    rw [he']

private theorem prod_le : e.prod m ≤ encoded E Ω := by
  classical
  refine sup_le ?_ ?_
  · intro S hs
    obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact ⟨0,Prod.fst ⁻¹' U,measurable_const,measurable_fst hU,fun _ _ => Iff.rfl⟩
  · intro S hs
    obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let f : Ω → Seq := fun ω _ => U.indicator 1 ω
    have hf : Measurable f := Measurable.of_eval fun _ => measurable_const.indicator hU
    have hm : Measurable (fun z : E × Seq => z.2 0) :=
      (measurable_pi_apply _).comp measurable_snd
    refine ⟨f,_,hf,hm (measurableSet_singleton (1:ℕ)),fun x ω => ?_⟩
    by_cases hω : ω ∈ U <;> simp [f,hω]

theorem project [StandardBorelSpace E] {μ : Measure Ω} [SFinite μ]
    {S : Set (E × Ω)} (hs : MeasurableSet S) :
    NullMeasurableSet (Prod.snd '' S) μ := by
  obtain ⟨f,A,hf,ha,he⟩ := prod_le S hs
  have h : Prod.snd '' S = f ⁻¹' (Prod.snd '' A) := by
    ext ω
    constructor
    · rintro ⟨⟨x,ω⟩,hw,rfl⟩
      exact ⟨_,(he x ω).mp hw,rfl⟩
    rintro ⟨⟨x,y⟩,hy,h⟩
    change y = f ω at h
    subst y
    exact ⟨_,(he x ω).mpr hy,rfl⟩
  rw [h]
  have h' := ha.analyticSet_image measurable_snd
  exact (analytic (μ := μ.map f) h').preimage (hf.quasiMeasurePreserving μ)

theorem forall_section [StandardBorelSpace E] {μ : Measure Ω} [SFinite μ]
    {p : E → Ω → Prop} (hp : MeasurableSet {z : E × Ω | p z.1 z.2}) :
    NullMeasurableSet {ω | ∀ x, p x ω} μ := by
  have h : {ω | ∀ x, p x ω} = (Prod.snd '' {z : E × Ω | p z.1 z.2}ᶜ)ᶜ := by
    ext ω
    simp
  rw [h]
  exact (project hp.compl).compl

end LevyIntegration.Projection
