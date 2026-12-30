module

public import LevyIntegration.StochasticExponential.PairSolution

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
      leftLim (realPath Y ω) s * (1 + pathDelta (realPath X ω) s) :=
  (B.solves_pair_iff.mp hy).jumps (B.pair_process_iff.mp hx) hr

/-- The reverse Itô transform is the absolutely convergent signed jump product. -/
theorem SolvesExponential.transformed (hy : B.SolvesExponential H Y)
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y t ω * Real.exp (-X t ω) * Real.exp (bracket (B.σ • H) (B.σ • H) t ω / 2) =
        jumpProduct X t ω :=
  (B.solves_pair_iff.mp hy).transformed (B.pair_process_iff.mp hx) hr

/-- Indistinguishability among all right-continuous solutions, also after
a jump of size -1. No sign, positivity or moment bound on the solution. -/
theorem SolvesExponential.unique (hy : B.SolvesExponential H Y)
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = B.stochasticExponential H X t ω :=
  (B.solves_pair_iff.mp hy).unique (B.pair_process_iff.mp hx) hr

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
