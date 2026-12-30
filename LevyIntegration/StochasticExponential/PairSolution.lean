module

public import LevyIntegration.StochasticExponential.Pair

@[expose] public section

/-! # Uniqueness through negative and vanishing jump factors -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential
variable {W : ξ.GaussianWhite} {H' G' : Field d Ω}

namespace GaussianWhite

/-- Jump multiplier of any solution, simultaneously at every positive time. -/
theorem SolvesPairExponential.jumps (hy : W.SolvesPairExponential H G Y)
    (hx : W.PairProcess H G X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → realPath Y ω s =
      leftLim (realPath Y ω) s * (1 + pathDelta (realPath X ω) s) := by
  filter_upwards [hy.pair_jumps hx hr,hx.cadlag hr,hy.cadlag] with ω hj hu hv
  intro s hs
  have h := hj s hs
  have hc (i : Bool) : IsCadlag (fun t => MixedBasis.SolvesExponential.pair X Y i t ω) := by
    cases i
    · exact hu
    exact hv.sub continuous_const.isCadlag
  have hl := MixedBasis.SolvesExponential.pair_left X hu hv hs
  dsimp only at h
  rw [hl,vectorPath_leftLim hc hs] at h
  rw [vectorPath_leftLim hc hs] at hl
  rw [pathDelta,realPath_left hu hs,realPath_left hv hs,
    ← leftEval_eq_leftLim hv (Real.toNNReal_pos.mpr hs)]
  simp only [MixedBasis.SolvesExponential.pair,vectorPath,Bool.false_eq_true,ite_true,ite_false] at h hl
  unfold realPath
  linarith

/-- The reverse Itô transform is the absolutely convergent signed jump product. -/
theorem SolvesPairExponential.transformed (hy : W.SolvesPairExponential H G Y)
    (hx : W.PairProcess H G X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y t ω * Real.exp (-X t ω) * Real.exp (bracket G G t ω / 2) =
        jumpProduct X t ω := by
  have hito := pair_ito_process (hy.pair_process hx) (hy.pair_right hr) reverseTest_smooth
    (hy.zero_gradient hx hr) (ae_of_all _ fun _ => continuous_const.isRightContinuous)
  filter_upwards [hito,hy.pair_density (hx.cadlag hr),hy.pair_jumps hx hr,
    hx.density,hx.squareJumps hr,hx.zero,hy.initial,
    ae_all_iff.mpr fun i => (hy.pair_process hx i).cadlag (hy.pair_right hr i)]
      with ω hi hd hj he hs hu hv hc
  have hw := vectorPath_cadlag hc
  have hrev := reverse_decomposition hw hd hj hi
  have h₀ : reduced (vectorPath (MixedBasis.SolvesExponential.pair X Y) ω) 0 = 1 := by
    simp [reduced,reverseTest,vectorPath,MixedBasis.SolvesExponential.pair,hu,hv]
  have ha := reverse_rule (hw.continuous_comp reverseTest_smooth.continuous)
    h₀ he.1 hs.factors hrev
  intro t
  have h := ha t t.property
  change reduced _ t * Exponential.correction volume (pairHalfDensity G ω) t = jumpProduct X t ω at h
  rw [Exponential.correction,he.2,realPath,Real.toNNReal_coe] at h
  simpa [reduced,reverseTest,vectorPath,MixedBasis.SolvesExponential.pair] using h

/-- Indistinguishability among all right-continuous solutions, also after
a jump of size -1. No sign, positivity or moment bound on the solution. -/
theorem SolvesPairExponential.unique (hy : W.SolvesPairExponential H G Y)
    (hx : W.PairProcess H G X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = pairExponential G X t ω := by
  filter_upwards [hy.transformed hx hr] with ω hω
  intro t
  rw [pairExponential,pairMultiplier,← hω t,mul_assoc (Y t ω * _),
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,mul_one]

/-- A single signed product solves the two-integrand equation on all
finite horizons, with uniqueness up to indistinguishability. -/
theorem exists_unique_pair_doleansDade (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) (ha : ξ.LocallyAdmissible H) (he : LocallyFiniteEnergy G P) :
    ∃ X, W.PairProcess H G X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      W.SolvesPairExponential H G (pairExponential G X) ∧
      ∀ Y, W.SolvesPairExponential H G Y →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = pairExponential G X t ω := by
  obtain ⟨X,hx,_,hc⟩ := (W.pair_process_criterion hp hg).mpr ⟨ha,he⟩
  have hr := ae_of_all P fun ω => (hc ω).isRightContinuous
  exact ⟨X,hx,hc,hx.doleansDade_equation hr,fun _ hy => hy.unique hx hr⟩

end GaussianWhite
end LevyIntegration.Noise
