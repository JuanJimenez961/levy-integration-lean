module

public import LevyIntegration.StochasticExponential.WhiteSolution

@[expose] public section

/-! # The stochastic exponential for spatially colored Gaussian noise -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

namespace GaussianWhite

variable {W : ξ.GaussianWhite}
variable {κ : Space d → ℝ}

omit m in
theorem color_lag (κ : Space d → ℝ) (Y : ℝ≥0 → Ω → ℝ) (H : Field d Ω) :
    color κ (lag d Y * H) = lag d Y * color κ H := by
  funext z
  simp only [color,spatial,Pi.mul_apply,lag,leftWeight,mul_assoc,integral_const_mul]

theorem convolvable_lag (hc : Convolvable κ H P) (Y : ℝ≥0 → Ω → ℝ) :
    Convolvable κ (lag d Y * H) P := by
  filter_upwards [hc] with z hz
  simpa only [Pi.mul_apply,lag,leftWeight,mul_assoc] using
    hz.const_mul (leftEval Y z.1.1.toNNReal z.2)

structure SolvesColoredExponential (W : ξ.GaussianWhite) (κ : Space d → ℝ)
    (H : Field d Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : W.IsColoredProcess κ (lag d Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

theorem solvesColored_iff (hk : Measurable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) :
    W.SolvesColoredExponential κ H Y ↔ W.SolvesExponential (color κ H) Y := by
  constructor
  · intro h
    exact ⟨by simpa only [color_lag] using h.equation.process,h.right⟩
  intro h
  exact ⟨⟨hk,(lag_predictable h.adapted).mul hp,convolvable_lag hc Y,
    by rw [color_lag]; exact h.equation⟩,h.right⟩

theorem IsColoredProcess.exponential_equation (hx : W.IsColoredProcess κ H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.SolvesColoredExponential κ H (exponential (color κ H) X) :=
  (solvesColored_iff hx.kernel hx.predictable hx.convolution).mpr
    (hx.process.exponential_equation hr)

theorem SolvesColoredExponential.unique (hy : W.SolvesColoredExponential κ H Y)
    (hx : W.IsColoredProcess κ H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = exponential (color κ H) X t ω :=
  ((solvesColored_iff hx.kernel hx.predictable hx.convolution).mp hy).unique hx.process hr

theorem exists_unique_colored_exponential (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hp : ξ.Predictable H) (hc : Convolvable κ H P) (he : LocallyFiniteEnergy (color κ H) P) :
    ∃ X, W.IsColoredProcess κ H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      W.SolvesColoredExponential κ H (exponential (color κ H) X) ∧
      ∀ Y, W.SolvesColoredExponential κ H Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = exponential (color κ H) X t ω := by
  obtain ⟨X,hx,hr,h,hu⟩ := W.exists_unique_exponential (hp.color hk) he
  exact ⟨X,⟨hk,hp,hc,hx⟩,hr,(solvesColored_iff hk hp hc).mpr h,
    fun _ hy => hu _ ((solvesColored_iff hk hp hc).mp hy)⟩

end GaussianWhite
end LevyIntegration.Noise
