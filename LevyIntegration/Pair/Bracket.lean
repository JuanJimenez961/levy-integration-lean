module

public import LevyIntegration.Pair.Process
public import LevyIntegration.Quadratic.Poisson

@[expose] public section

/-! # Actual jumps and quadratic variation with separate integrands -/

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

theorem PairProcess.add (hx : W.PairProcess H G X) (hy : W.PairProcess H' G' Y) :
    W.PairProcess (H+H') (G+G') (X+Y) := by
  refine ⟨hx.jumpField.add hy.jumpField,hx.gaussianField.add hy.gaussianField,fun t => ?_⟩
  have he (F L : Field d Ω) : upTo t (F+L) = upTo t F + upTo t L := by
    funext z
    simp only [upTo,indicator,Pi.add_apply]
    split <;> simp
  rw [he,he]
  exact (hx.value t).add (hy.value t)

theorem PairProcess.jumps (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t)) := by
  obtain ⟨J,Z,hj,_,hc,rfl⟩ := hx.components
  filter_upwards [hj.jumps hx.jumpField (rightContinuous_left hr (ae_of_all _ hc))] with ω hω
  intro t ht
  rw [Pi.add_apply,Pi.add_apply,add_sub_right_comm]
  exact (hω t ht).add (hc ω).continuousWithinAt.tendsto

def pairVariation (ξ : Noise d P) (H G : Field d Ω) :=
  realPath (bracket G G) + realPath (ξ.jumpSquare H)

theorem PairProcess.gridVariation (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hT : 0 < T) :
    GridVariation P T (realPath X) (pairVariation ξ H G) := by
  obtain ⟨J,Z,hj,hz,hc,rfl⟩ := hx.components
  have hg := hz.gridVariation (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt) hT
  rw [add_comm J Z]
  exact hj.gridVariation_add hx.jumpField (rightContinuous_left hr (ae_of_all _ hc)) hT hg
    (ae_of_all _ hc) (fun _ => hz.adapted.measurable.aemeasurable)
    (fun _ => (bracket_adapted hz.predictable hz.predictable).measurable.aemeasurable)

variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable {L : ι → Field d Ω} {U Z : ι → ℝ≥0 → Ω → ℝ}

theorem pair_jumps [Countable ι] (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i =
        sliceValue (ξ.N ω) (jump (F i) ω) s := by
  filter_upwards [ae_all_iff.mpr fun i => (hv i).jumps (hr i)] with ω hω
  intro s hs i
  have hl : leftLim (vectorPath V ω) s = fun j =>
      V j s.toNNReal ω - sliceValue (ξ.N ω) (jump (F j) ω) s := by
    refine leftLim_eq_of_tendsto (tendsto_pi_nhds.mpr fun j => ?_)
    have h := (hω j s.toNNReal (Real.toNNReal_pos.mpr hs)).comp (toNNReal_left hs)
    rw [Real.coe_toNNReal _ hs.le] at h
    exact h
  rw [hl]
  exact sub_sub_cancel _ _

theorem pair_polarization [Countable ι] (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i j, ∀ t ∈ Icc 0 T,
      (pairVariation ξ (F i+F j) (L i+L j) ω t - pairVariation ξ (F i) (L i) ω t -
        pairVariation ξ (F j) (L j) ω t) / 2 =
        (continuousBracket T L ω).entry i j t + ξ.jumpCross (F i) (F j) ω t := by
  have hg (i) := (hv i).gaussianField
  have he (i) := (hv i).finite.2
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [continuousBracket_spec hg he hT,
    bracket_polarization (hg i) (hg j) (he i) (he j) hT] with ω hd hh
  intro t ht
  simp only [pairVariation,Pi.add_apply,jumpCross,(hd i j).2 t ht,hh t ht]
  ring

end GaussianWhite
end LevyIntegration.Noise
