module

public import LevyIntegration.Quadratic.JumpSeries
public import LevyIntegration.Ito.RawProbability

@[expose] public section

/-! # Continuous covariation matrix for a family of stochastic integrals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

namespace GaussianWhite

/-- The clock is Lebesgue measure. An exceptional non-integrable entry is
set to zero so that the matrix is defined for every outcome. -/
def continuousBracket (T : ℝ) (F : ι → Field d Ω) (ω : Ω) : ContinuousBracket ι T := by
  classical
  refine ⟨volume,inferInstance,(fun i j =>
    if IntegrableOn (density (F i) (F j) ω) (Icc 0 T) volume then
      density (F i) (F j) ω else 0),?_⟩
  intro i j
  split
  · assumption
  · exact integrableOn_zero

theorem continuousBracket_spec [Countable ι] (hp : ∀ i, ξ.Predictable (F i))
    (he : ∀ i, LocallyFiniteEnergy (F i) P) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i j, (continuousBracket T F ω).density i j = density (F i) (F j) ω ∧
      ∀ t ∈ Icc 0 T, (continuousBracket T F ω).entry i j t =
        realPath (bracket (F i) (F j)) ω t := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [bracket_density (hp i) (hp j) (he i) (he j) hT] with ω hi
  have hd : (continuousBracket T F ω).density i j = density (F i) (F j) ω :=
    ite_eq_left hi.1
  refine ⟨hd,fun t ht => ?_⟩
  rw [ContinuousBracket.entry,hd,hi.2 t ht]
  rfl

theorem bracket_polarization (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallyFiniteEnergy H P) (hf : LocallyFiniteEnergy G P) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      realPath (bracket (H+G) (H+G)) ω t = realPath (bracket H H) ω t +
        realPath (bracket G G) ω t + 2 * realPath (bracket H G) ω t := by
  filter_upwards [product_integrableOn hp hp he he hT,product_integrableOn hg hg hf hf hT,
    product_integrableOn hp hg he hf hT] with ω h1 h2 h3
  intro t ht
  have hm := slab_mono d ht.2
  simp only [bracket_eq_setIntegral ht.1]
  rw [← integral_add (h1.mono_set hm) (h2.mono_set hm),← integral_const_mul]
  erw [← integral_add ((h1.mono_set hm).add (h2.mono_set hm)) ((h3.mono_set hm).const_mul 2)]
  congr 1
  funext y
  simp only [Pi.add_apply]
  ring

end GaussianWhite

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

/-- The continuous bracket of mixed integrals. Scaling the fields before
forming their spatial inner products includes the degenerate case σ = 0. -/
def continuousBracket (B : ξ.MixedBasis) (T : ℝ) (F : ι → Field d Ω) :=
  GaussianWhite.continuousBracket T (fun i => B.σ • F i)

theorem continuousBracket_spec [Countable ι] (hv : ∀ i, B.IsProcess (F i) (V i)) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i j, (B.continuousBracket T F ω).density i j =
        density (B.σ • F i) (B.σ • F j) ω ∧
      ∀ t ∈ Icc 0 T, (B.continuousBracket T F ω).entry i j t =
        realPath (bracket (B.σ • F i) (B.σ • F j)) ω t :=
  GaussianWhite.continuousBracket_spec (fun i => (hv i).predictable.smul _)
    (fun i => ((B.locally_iff (hv i).predictable).mp (hv i).locally).2) hT

theorem total_polarization [Countable ι] (hv : ∀ i, B.IsProcess (F i) (V i)) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i j, ∀ t ∈ Icc 0 T,
      (B.quadraticVariation (F i + F j) ω t - B.quadraticVariation (F i) ω t -
        B.quadraticVariation (F j) ω t) / 2 =
        (B.continuousBracket T F ω).entry i j t + ξ.jumpCross (F i) (F j) ω t := by
  have he (i) := ((B.locally_iff (hv i).predictable).mp (hv i).locally).2
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [continuousBracket_spec hv hT,
    bracket_polarization ((hv i).predictable.smul _) ((hv j).predictable.smul _)
      (he i) (he j) hT] with ω hd hh
  intro t ht
  simp only [quadraticVariation,Pi.add_apply,smul_add,jumpCross,(hd i j).2 t ht,hh t ht]
  ring

end MixedBasis
end LevyIntegration.Noise
