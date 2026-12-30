module

public import LevyIntegration.Spatial.Uniform

@[expose] public section

/-! # Time-preserving transport to a general spatial measure -/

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

/-- The spatial coordinate is allowed to depend on the current time.
Only points in the domain contribute to the transported integral. -/
structure Transport (d : ℕ) (μ : Measure (ℝ × E)) where
  domain : Set (ST d)
  measurable : MeasurableSet domain
  loc : ST d → E
  preserving : MeasurePreserving (fun y : ST d => (y.1,loc y)) ((base d).restrict domain) μ

namespace Transport

variable (T : Transport d μ)

def point (y : ST d) := (y.1,T.loc y)

theorem point_measurable : Measurable T.point := T.preserving.measurable

theorem loc_measurable : Measurable T.loc := T.point_measurable.snd

def coord : Space 1 → ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ ∘ (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm

theorem coord_preserving : MeasurePreserving coord :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

/-- The stronger pointwise transport of a time-dependent family.
This identifies the spatial integral in the continuous covariance density. -/
def Fiberwise (κ : Kernel ℝ E) : Prop :=
  ∀ t, MeasurePreserving (fun x => T.loc (t,x))
    (volume.restrict (Prod.mk t ⁻¹' T.domain)) (κ t)

variable [Nonempty E] [StandardBorelSpace E]

theorem exists_fiberwise (κ : Kernel ℝ E) [IsSFiniteKernel κ] :
    ∃ T : Transport 1 (volume.restrict (Ioi 0) ⊗ₘ κ), T.Fiberwise κ := by
  obtain ⟨A,g,ha,hg,ht⟩ := sample_space κ
  let U := fun y : ST 1 => (y.1,coord y.2)
  have hu : Measurable U :=
    measurable_fst.prodMk (coord_preserving.measurable.comp measurable_snd)
  let G := fun y : ST 1 => (y.1,g (U y))
  have hm : Measurable G := measurable_fst.prodMk (hg.comp hu)
  refine ⟨⟨U ⁻¹' A,hu ha,g ∘ U,hm,Measure.ext fun s hs => ?_⟩,
    fun t => (ht t).comp (coord_preserving.restrict_preimage (measurable_prodMk_left (x := t) ha))⟩
  change ((base 1).restrict (U ⁻¹' A)).map G s = _
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hm hs),base,
    Measure.prod_apply ((hm hs).inter (hu ha)),Measure.compProd_apply hs]
  refine lintegral_congr fun t => ?_
  have hts : MeasurableSet (Prod.mk t ⁻¹' s) := measurable_prodMk_left hs
  have he := ((ht t).comp (coord_preserving.restrict_preimage
    (measurable_prodMk_left (x := t) ha))).measure_preimage hts.nullMeasurableSet
  rw [Measure.restrict_apply' (coord_preserving.measurable (measurable_prodMk_left ha))] at he
  exact he

theorem exists_kernel (κ : Kernel ℝ E) [IsSFiniteKernel κ] :
    Nonempty (Transport 1 (volume.restrict (Ioi 0) ⊗ₘ κ)) :=
  ⟨(exists_fiberwise κ).choose⟩

/-- A fixed construction for positive Lebesgue time and a measurable
family of spatial measures. -/
def ofKernel (κ : Kernel ℝ E) [IsSFiniteKernel κ] :
    Transport 1 (volume.restrict (Ioi 0) ⊗ₘ κ) :=
  (exists_fiberwise κ).choose

theorem ofKernel_fiberwise (κ : Kernel ℝ E) [IsSFiniteKernel κ] :
    (ofKernel κ).Fiberwise κ :=
  (exists_fiberwise κ).choose_spec

theorem exists_measure_fiberwise (ν : Measure E) [SFinite ν] :
    ∃ T : Transport 1 ((volume.restrict (Ioi 0)).prod ν), T.Fiberwise (Kernel.const ℝ ν) := by
  rw [← Measure.compProd_const]
  exact exists_fiberwise (Kernel.const ℝ ν)

def ofMeasure (ν : Measure E) [SFinite ν] :
    Transport 1 ((volume.restrict (Ioi 0)).prod ν) :=
  (exists_measure_fiberwise ν).choose

theorem ofMeasure_fiberwise (ν : Measure E) [SFinite ν] :
    (ofMeasure ν).Fiberwise (Kernel.const ℝ ν) :=
  (exists_measure_fiberwise ν).choose_spec

end Transport
end Spatial
end LevyIntegration
