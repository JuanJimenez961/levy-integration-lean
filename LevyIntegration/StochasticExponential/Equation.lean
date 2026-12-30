module

public import LevyIntegration.StochasticExponential.PairEquation

@[expose] public section

/-! # The Doléans–Dade integral equation with signed jumps and continuous noise -/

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

/-- A right-continuous solution of Y = 1 + (Y₋ H) ⋅ L. This uses the full
Daniell integral. Adaptedness, the initial value and càdlàg paths follow. -/
structure SolvesExponential (B : ξ.MixedBasis) (H : Field d Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : B.IsProcess (lag d Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

theorem solves_pair_iff (B : ξ.MixedBasis) :
    B.SolvesExponential H Y ↔ B.white.SolvesPairExponential H (B.σ • H) Y := by
  have he : B.σ • (lag d Y * H) = lag d Y * (B.σ • H) := by
    funext z
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  constructor
  · intro hy
    have hv := B.pair_process_iff.mp hy.equation
    rw [he] at hv
    exact ⟨hv,hy.right⟩
  intro hy
  exact ⟨B.pair_process_iff.mpr (he.symm ▸ hy.equation),hy.right⟩

theorem SolvesExponential.initial (hy : B.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 1 := (B.solves_pair_iff.mp hy).initial

theorem SolvesExponential.adapted (hy : B.SolvesExponential H Y) :
    Adapted ξ.F Y := (B.solves_pair_iff.mp hy).adapted

theorem SolvesExponential.cadlag (hy : B.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := (B.solves_pair_iff.mp hy).cadlag

/-- Existence for the signed product, including jumps through or to zero.
There is no square-integrability condition on the large jumps. -/
theorem IsProcess.doleansDade_equation (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.SolvesExponential H (B.stochasticExponential H X) :=
  B.solves_pair_iff.mpr ((B.pair_process_iff.mp hx).doleansDade_equation hr)

end MixedBasis
end LevyIntegration.Noise
