module

public import LevyIntegration.Source.Product
public import LevyIntegration.Future.Basis
public import LevyIntegration.Calculus.Laws

@[expose] public section

/-! # Adding an independent Gaussian part to any existing jump model -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}

namespace IndependentExtension

open Gaussian

variable (ξ : Noise d P)

abbrev sampleLaw (d : ℕ) (P : Measure Ω) := P.prod (law (Test d))

abbrev Samples (d : ℕ) (P : Measure Ω) :=
  NullMeasurableSpace (Ω × (Test d → ℝ)) (sampleLaw d P)

abbrev probabilityMeasure (d : ℕ) (P : Measure Ω) : Measure (Samples d P) :=
  (sampleLaw d P).completion

def projection (d : ℕ) (P : Measure Ω) : Samples d P → Ω := Prod.fst ∘ forget (sampleLaw d P)

theorem preserving (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (projection d P) (probabilityMeasure d P) P :=
  measurePreserving_fst.comp (forget_preserving _)

def carrier : Noise d (probabilityMeasure d P) :=
  letI := ξ.isProbability
  letI := ξ.sigmaFinite
  ((PoissonDriver.ofNoise ξ).left (filtration d) (law (Test d))).noise ξ.b ξ.noZero ξ.levy

def isonormal : (carrier ξ).Isonormal :=
  letI := ξ.isProbability
  ((GaussianDriver.canonical d).right ξ.F P).isonormal (carrier ξ) rfl

def basis (σ : ℝ) : (carrier ξ).MixedBasis := (isonormal ξ).mixedBasis σ

theorem projection_adapted (s : ℝ≥0) :
    Measurable[(carrier ξ).F s,ξ.F s] (projection d P) :=
  (@measurable_fst Ω (Test d → ℝ) (ξ.F s) (filtration d s)).comp
    (forget_adapted (joined ξ.F (filtration d)) (sampleLaw d P) s)

theorem projection_predictable :
    Measurable[(carrier ξ).F.predictable,ξ.F.predictable] (Prod.map id (projection d P)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ (⟨A,hA,rfl⟩ | ⟨s,A,hA,rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (projection_adapted ξ ⊥ hA)
  · exact measurableSet_predictable_Ioi_prod (projection_adapted ξ s hA)

def liftField (H : Field d Ω) : Field d (Samples d P) := H ∘ Prod.map id (projection d P)

theorem lift_predictable {H : Field d Ω} (hp : ξ.Predictable H) :
    (carrier ξ).Predictable (liftField (P := P) H) := by
  have := ξ.isProbability
  exact ⟨hp.measurable.comp (measurable_id.prodMap (preserving d P).measurable),
    hp.predictable.comp (@Measurable.prodMap _ _ _ _ _ _ _ (borel (Space d))
      _ _ (projection_predictable ξ) (@measurable_id _ (borel (Space d))))⟩

/-- Existing jump integrals retain their values under the projection. -/
theorem lift_integral {H : Field d Ω} {I : Ω → ℝ} (hi : ξ.IsIntegral H I) :
    (carrier ξ).IsIntegral (liftField (P := P) H) (I ∘ projection d P) := by
  have := ξ.isProbability
  refine ⟨(preserving d P).quasiMeasurePreserving.ae hi.1,fun ε hε => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi.2 ε hε)
    (fun _ => bot_le) (fun n => (preserving d P).measure_preimage_le
      {ω | ε ≤ edist (ξ.approx H n ω) (I ω)})

theorem lift_process {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ} (hx : ξ.IsIntegralProcess H X) :
    (carrier ξ).IsIntegralProcess (liftField (P := P) H) (fun t => X t ∘ projection d P) := by
  intro t
  have he : Noise.upTo t (liftField (P := P) H) =
      liftField (P := P) (Noise.upTo t H) := by
    rfl
  rw [he]
  exact lift_integral ξ (hx t)

end IndependentExtension

end LevyIntegration.Source
