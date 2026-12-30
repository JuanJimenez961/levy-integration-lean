module

public import LevyIntegration.StochasticExponential.Solution
public import LevyIntegration.Calculus.Poisson

@[expose] public section

/-! # The signed stochastic exponential with no auxiliary Gaussian data -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

theorem IsIntegralProcess.initial (hx : ξ.IsIntegralProcess H X) : ∀ᵐ ω ∂P, X 0 ω = 0 := by
  let _ := ξ.isProbability
  have h := hx 0
  rw [upTo_initial] at h
  exact tendstoInMeasure_ae_unique h.2 ξ.isIntegral_zero.2

theorem IsIntegralProcess.squareJumps (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, SquareJumps (realPath X ω) :=
  squareJumps_of_slices hp hx.locally (hx.jumps hp hr)

def jumpExponential (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  jumpProduct X t ω * Real.exp (X t ω)

theorem IsIntegralProcess.jumpExponential_eq (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, jumpExponential X t ω = ddPath (fun s => X s ω) t := by
  filter_upwards [hx.initial,hx.cadlag hp hr] with ω h₀ hc
  intro t
  rw [jumpExponential,jumpProduct,ddPath,h₀,sub_zero,mul_comm]
  congr 1
  apply tprod_congr
  intro s
  by_cases hs : s ∈ Ioc 0 (t:ℝ)
  · rw [indicator_of_mem hs,factors,pathDelta,realPath_left hc hs.1,pathJump,ite_eq_left hs,
      add_comm,sub_add_cancel]
    rfl
  simp [hs,pathJump,ddFactor]

theorem IsIntegralProcess.weight (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (ha : Adapted ξ.F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) :
    ∃ I, ξ.IsIntegral (upTo T.toNNReal (lag d Y * H)) I ∧
      TendstoInMeasure P (fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n) atTop I := by
  obtain ⟨I,hi,ht⟩ := ξ.jump_laws.scalar_sums hp (fun t => ⟨hp.upTo t,hx t⟩) ha hc hT
  exact ⟨I,hi.2,ht⟩

structure SolvesJumpExponential (ξ : Noise d P) (H : Field d Ω) (Y : ℝ≥0 → Ω → ℝ) :
    Prop where
  adapted : Adapted ξ.F Y
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)
  equation : ξ.IsIntegralProcess (lag d Y * H) (fun t ω => Y t ω - 1)

end LevyIntegration.Noise
