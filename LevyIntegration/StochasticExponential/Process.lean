module

public import LevyIntegration.StochasticExponential.Components

@[expose] public section

/-! # The signed stochastic exponential of a mixed Lévy integral -/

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

theorem IsProcess.initial (hx : B.IsProcess H X) : ∀ᵐ ω ∂P, X 0 ω = 0 := hx.zero

def halfDensity (B : ξ.MixedBasis) (H : Field d Ω) (ω : Ω) (s : ℝ) :=
  density (B.σ • H) (B.σ • H) ω s / 2

def multiplier (B : ξ.MixedBasis) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  jumpProduct X t ω * Real.exp (-(bracket (B.σ • H) (B.σ • H) t ω / 2))

/-- The driver starts at zero. The product includes every signed jump up to
and including the observation time. The bracket uses only the Gaussian part. -/
def stochasticExponential (B : ξ.MixedBasis) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  B.multiplier H X t ω * Real.exp (X t ω)

theorem IsProcess.density (hx : B.IsProcess H X) :
    ∀ᵐ ω ∂P, LocalDensity (B.halfDensity H ω) ∧
      ∀ t : ℝ, primitive volume (B.halfDensity H ω) t =
        realPath (bracket (B.σ • H) (B.σ • H)) ω t / 2 :=
  (B.pair_process_iff.mp hx).density

theorem IsProcess.multiplier_adapted (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Adapted ξ.F (B.multiplier H X) :=
  (B.pair_process_iff.mp hx).multiplier_adapted hr

theorem IsProcess.exponential_adapted (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Adapted ξ.F (B.stochasticExponential H X) :=
  (B.pair_process_iff.mp hx).exponential_adapted hr

theorem IsProcess.correction (hx : B.IsProcess H X) :
    ∀ᵐ ω ∂P, LocalDensity (fun s => -B.halfDensity H ω s) ∧
      realPath (B.multiplier H X) ω = product (factors (realPath X ω)) *
        Exponential.correction volume (fun s => -B.halfDensity H ω s) :=
  (B.pair_process_iff.mp hx).correction

theorem IsProcess.multiplier_cadlag (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => B.multiplier H X t ω) :=
  (B.pair_process_iff.mp hx).multiplier_cadlag hr

theorem IsProcess.exponential_cadlag (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => B.stochasticExponential H X t ω) :=
  (B.pair_process_iff.mp hx).exponential_cadlag hr

theorem IsProcess.formula (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
      Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
      Multipliable (fun s => ddFactor (j s)) ∧
      B.stochasticExponential H X t ω =
        Real.exp (X t ω - X 0 ω - bracket (B.σ • H) (B.σ • H) t ω / 2) *
          ∏' s, ddFactor (j s) ∧
      (B.stochasticExponential H X t ω = 0 ↔ ∃ s, j s = -1) :=
  (B.pair_process_iff.mp hx).formula hr

end MixedBasis
end LevyIntegration.Noise
