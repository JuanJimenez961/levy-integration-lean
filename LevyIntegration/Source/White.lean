module

public import LevyIntegration.Source.Driver
public import LevyIntegration.Gaussian.Version

@[expose] public section

/-! # White noise on a canonical complete probability space

Only the spatial dimension is an input. The same process can be used
with spatial convolution through the colored integration interface.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace LevyIntegration.Source.Gaussian

variable {d : ℕ} {s t : ℝ≥0}

open Noise

abbrev SpaceOfSamples (d : ℕ) := NullMeasurableSpace (Test d → ℝ) (law (Test d))

abbrev probabilityMeasure (d : ℕ) : Measure (SpaceOfSamples d) := (law (Test d)).completion

instance probabilityMeasure_probability (d : ℕ) : IsProbabilityMeasure (probabilityMeasure d) :=
  probability_completion _

def carrier (d : ℕ) : Noise d (probabilityMeasure d) :=
  noJumps d (probabilityMeasure d) (augmented (filtration d) (law (Test d)))

def isonormal (d : ℕ) : (carrier d).Isonormal :=
  (GaussianDriver.canonical d).isonormal (carrier d) rfl

def white (d : ℕ) : (carrier d).GaussianWhite := (isonormal d).toGaussianWhite

theorem deterministic_law (x : Test d) :
    (probabilityMeasure d).map ((isonormal d).W x) =
      gaussianReal 0 (‖x‖ ^ 2).toNNReal := (isonormal d).law x

theorem continuous_process {H : Field d (SpaceOfSamples d)} (hp : (carrier d).Predictable H)
    (he : GaussianWhite.LocallyFiniteEnergy H (probabilityMeasure d)) :
    ∃ X, (white d).IsProcess H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y (carrier d).F (probabilityMeasure d))
        (carrier d).F X (probabilityMeasure d) :=
  ((white d).process_criterion hp).mpr he

theorem colored_process {κ : Space d → ℝ} {H : Field d (SpaceOfSamples d)}
    (hk : Measurable κ) (hp : (carrier d).Predictable H)
    (hc : Convolvable κ H (probabilityMeasure d))
    (he : GaussianWhite.LocallyFiniteEnergy (color κ H) (probabilityMeasure d)) :
    ∃ X, (white d).IsColoredProcess κ H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y (carrier d).F (probabilityMeasure d))
        (carrier d).F X (probabilityMeasure d) :=
  ((white d).colored_process_criterion hk hp hc).mpr he

end LevyIntegration.Source.Gaussian
