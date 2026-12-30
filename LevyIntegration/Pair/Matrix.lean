module

public import LevyIntegration.Pair.Bracket

@[expose] public section

/-! # Matrix covariation for paired processes -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {H' G' : Field d Ω}
variable {W : ξ.GaussianWhite} {B : ξ.MixedBasis}

namespace GaussianWhite

variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable {L : ι → Field d Ω} {U Z : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] {f : (ι → ℝ) → ℝ}

theorem pair_jumpCross_interval (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) (i j : ι) :
    ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      HasSum (fun s : Ioc 0 T => (Ioc a b).indicator
        (fun _ => jumpValue T (vectorPath V ω) (incrementProduct i j) s) s)
        (ξ.jumpCross (F i) (F j) ω b - ξ.jumpCross (F i) (F j) ω a) := by
  have hp (k) := (hv k).jumpField
  have ha (k) := (hv k).finite.1
  filter_upwards [pair_jumps hv hr,jumpCross_hasSum (hp i) (hp j) (ha i) (ha j)
    ((hv i).add (hv j)).finite.1 hT] with ω he hs
  intro a b ha' hab hb
  apply ((hs b ⟨ha'.trans hab,hb⟩).sub (hs a ⟨ha',hab.trans hb⟩)).congr_fun
  intro s
  simp only [jumpValue,incrementProduct,he _ s.property.1,indicator,mem_Ioc]
  have hp := s.property.1
  split_ifs <;> grind

theorem pair_polarizedClock (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) :
    ∀ᵐ ω ∂P, PolarizedClock (vectorPath V ω) (continuousBracket T L ω)
      (fun i => pairVariation ξ (F i) (L i) ω)
      (fun i j => pairVariation ξ (F i + F j) (L i + L j) ω) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [pair_polarization hv hT.le,pair_jumpCross_interval hv hr hT i j] with ω hp hj
  intro a b ha hab hb
  rw [ContinuousBracket.interval _ _ _ ha hab hb,(hj a b ha hab hb).tsum_eq,
    hp i j b ⟨ha.trans hab,hb⟩,hp i j a ⟨ha,hab.trans hb⟩]
  ring

theorem pair_rawCovariation (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) :
    RawCovariationInMeasure P (vectorPath V) (continuousBracket T L) := by
  refine rawCovariation_of_polarization hT
    (fun _ => Measurable.of_eval fun i => (hv i).adapted.measurable) ?_
    (fun i => (hv i).gridVariation (hr i) hT) ?_ (pair_polarizedClock hv hr hT)
  · filter_upwards [ae_all_iff.mpr fun i => (hv i).cadlag (hr i)] with ω hω
    exact vectorPath_cadlag hω
  intro i j
  refine ((hv i).add (hv j)).gridVariation ?_ hT
  filter_upwards [hr i,hr j] with ω hi hj
  exact fun t => (hi t).add (hj t)

end GaussianWhite
end LevyIntegration.Noise
