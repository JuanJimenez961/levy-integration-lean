module

public import LevyIntegration.StochasticExponential.Pair

@[expose] public section

/-! # Existence and uniqueness of the stochastic exponential on the whole time axis -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

/-- Jump multiplier of any solution, simultaneously at every positive time. -/
theorem SolvesExponential.jumps (hy : B.SolvesExponential H Y)
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → realPath Y ω s =
      leftLim (realPath Y ω) s * (1 + pathDelta (realPath X ω) s) := by
  filter_upwards [hy.pair_jumps hx hr,hx.cadlag hr,hy.cadlag] with ω hj hu hv
  intro s hs
  have h := hj s hs
  have hc (i : Bool) : IsCadlag (fun t => SolvesExponential.pair X Y i t ω) := by
    cases i
    · exact hu
    exact hv.sub continuous_const.isCadlag
  have hl := SolvesExponential.pair_left X hu hv hs
  dsimp only at h
  rw [hl,vectorPath_leftLim hc hs] at h
  rw [vectorPath_leftLim hc hs] at hl
  rw [pathDelta,realPath_left hu hs,realPath_left hv hs,
    ← leftEval_eq_leftLim hv (Real.toNNReal_pos.mpr hs)]
  simp only [SolvesExponential.pair,vectorPath,Bool.false_eq_true,ite_true,ite_false] at h hl
  unfold realPath
  linarith

/-- The reverse Itô transform is the absolutely convergent signed jump product. -/
theorem SolvesExponential.transformed (hy : B.SolvesExponential H Y)
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y t ω * Real.exp (-X t ω) * Real.exp (bracket (B.σ • H) (B.σ • H) t ω / 2) =
        jumpProduct X t ω := by
  have hito := ito_process (hy.pair_process hx) (hy.pair_right hr) reverseTest_smooth
    (hy.zero_gradient hx hr) (ae_of_all _ fun _ => continuous_const.isRightContinuous)
  filter_upwards [hito,hy.pair_density (hx.cadlag hr),hy.pair_jumps hx hr,
    hx.density,hx.squareJumps hr,hx.initial,hy.initial,
    ae_all_iff.mpr fun i => (hy.pair_process hx i).cadlag (hy.pair_right hr i)]
      with ω hi hd hj he hs hu hv hc
  have hw := vectorPath_cadlag hc
  have hrev := reverse_decomposition hw hd hj hi
  have h₀ : reduced (vectorPath (SolvesExponential.pair X Y) ω) 0 = 1 := by
    simp [reduced,reverseTest,vectorPath,SolvesExponential.pair,hu,hv]
  have ha := reverse_rule (hw.continuous_comp reverseTest_smooth.continuous)
    h₀ he.1 hs.factors hrev
  intro t
  have h := ha t t.property
  change reduced _ t * Exponential.correction (B.halfDensity H ω) t = jumpProduct X t ω at h
  rw [Exponential.correction,he.2,realPath,Real.toNNReal_coe] at h
  simpa [reduced,reverseTest,vectorPath,SolvesExponential.pair] using h

/-- Indistinguishability among all right-continuous solutions, also after
a jump of size -1. No sign, positivity or moment bound on the solution. -/
theorem SolvesExponential.unique (hy : B.SolvesExponential H Y)
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = B.stochasticExponential H X t ω := by
  filter_upwards [hy.transformed hx hr] with ω hω
  intro t
  rw [stochasticExponential,multiplier,← hω t,mul_assoc (Y t ω * _),
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,mul_one]

/-- From the predictable field and its local characteristic criterion,
construct the driver and the unique solution, represented by the signed
product with continuous correction. -/
theorem exists_unique_doleansDade (B : ξ.MixedBasis) (hp : ξ.Predictable H)
    (ha : B.LocallyAdmissible H) :
    ∃ X, B.IsProcess H X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      B.SolvesExponential H (B.stochasticExponential H X) ∧
      ∀ Y, B.SolvesExponential H Y →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = B.stochasticExponential H X t ω := by
  obtain ⟨X,hx,_,hc,_⟩ := B.exists_cadlag_stopped hp ha
  have hr := ae_of_all P fun ω => (hc ω).isRightContinuous
  exact ⟨X,hx,hc,hx.doleansDade_equation hr,fun _ hy => hy.unique hx hr⟩

end MixedBasis
end LevyIntegration.Noise
