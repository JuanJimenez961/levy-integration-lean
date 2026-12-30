module

public import LevyIntegration.DaniellCalculus.ProductRule

@[expose] public section

/-! # Existence and uniqueness of the stochastic exponential, including singular clocks -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

open Exponential

variable {B : Ω → Ito.Bracket Unit}

/-- A solution for every right-continuous version of the driver and
every representing bracket. The multiplier can change sign or vanish. -/
theorem IsProcess.doleansDade_equation (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hb : Ito.Bracket.Represents B P (vectorPath (fun _ : Unit => X))) :
    D.SolvesExponential H (doleansDade B X) := by
  have ha : Adapted ξ.F (doleansDade B X) := fun t =>
    (hx.multiplier_adapted h hr hb t).mul (hx.adapted h.continuous h.adapted t).exp
  have hc := hx.multiplier_cadlag h hr B
  refine ⟨(hx.exp_sums h hr hb).congr_field h ((lag_predictable ha).mul hx.predictable) ?_,?_⟩
  · filter_upwards [hc,hx.cadlag h hr] with ω hk hu
    exact fun _ hs x => lag_exp hk hu H hs x
  filter_upwards [hc,hx.cadlag h hr] with ω hk hu
  exact (hk.mul (hu.continuous_comp Real.continuous_exp)).isRightContinuous

/-- From a predictable locally integrable field to the signed solution
of Y = 1 + (Y₋ H) ⋅ D. Both the driver and its continuous bracket are
constructed. The solution is unique up to indistinguishability. -/
theorem Regular.exists_unique_doleansDade (h : D.Regular)
    (hp : ξ.Predictable H) (hi : D.LocallyIntegrable H) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (B : Ω → Ito.Bracket Unit), D.IsProcess H X ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      Ito.Bracket.Represents B P (vectorPath (fun _ : Unit => X)) ∧
      D.SolvesExponential H (doleansDade B X) ∧
      ∀ Y, D.SolvesExponential H Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = doleansDade B X t ω := by
  obtain ⟨X,hx,_,_,hc,_⟩ := (process_criterion h hp).mpr hi
  have hr := ae_of_all P fun ω => (hc ω).isRightContinuous
  obtain ⟨B,hb⟩ := h.exists_bracket (fun _ : Unit => hx) (fun _ => hr)
  have hs := hx.doleansDade_equation h hr (B := B) hb
  exact ⟨X,B,hx,hc,hb,hs,fun _ hy => hy.unique hs h hp hi⟩

end SimpleRule
end LevyIntegration.Noise
