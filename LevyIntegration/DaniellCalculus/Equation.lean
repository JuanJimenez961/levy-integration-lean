module

public import LevyIntegration.DaniellCalculus.Uniqueness

@[expose] public section

/-! # The Doléans–Dade equation over a Daniell rule -/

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

/-- The right-continuous equation driven by a Daniell simple rule. -/
structure SolvesExponential (D : ξ.SimpleRule) (H : Field d Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : D.IsProcess (lag d Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

theorem SolvesExponential.initial (hy : D.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 1 := hy.equation.initial.mono fun _ h => sub_eq_zero.mp h

theorem SolvesExponential.adapted (hy : D.SolvesExponential H Y) (h : D.Regular) :
    Adapted ξ.F Y := by
  intro t
  simpa only [Pi.add_def,sub_add_cancel] using
    (hy.equation.adapted h.continuous h.adapted t).add (measurable_const (a := (1:ℝ)))

theorem SolvesExponential.cadlag (hy : D.SolvesExponential H Y) (h : D.Regular) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := by
  filter_upwards [hy.equation.cadlag h
    (hy.right.mono fun _ hw t => (hw t).sub continuousWithinAt_const)] with ω hω
  simpa only [comp_def,Pi.add_apply,id_eq,sub_add_cancel] using hω.continuous_comp
    (continuous_id.add (continuous_const (y := (1:ℝ))))

/-- Uniqueness requires no division by a solution. In particular the
argument is valid at and after a jump of size −1. -/
theorem SolvesExponential.unique (hy : D.SolvesExponential H Y)
    (hz : D.SolvesExponential H Z) (h : D.Regular)
    (hp : ξ.Predictable H) (hi : D.LocallyIntegrable H) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  have hu : D.IsProcess (lag d Y * H - lag d Z * H) (Y-Z) := by
    have hsub := hy.equation.sub hz.equation h.continuous
    simpa only [Pi.sub_def,sub_sub_sub_cancel_right] using hsub
  have hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (Y-Z) t ω) := by
    filter_upwards [hy.right,hz.right] with ω hu hv using fun t => (hu t).sub (hv t)
  suffices hb : LagBound P (lag d Y * H - lag d Z * H) H (Y-Z) by
    filter_upwards [hu.zero_of_lag_bound h hr hp hi hb] with ω hω
    exact fun t => sub_eq_zero.mp (hω t)
  filter_upwards [hy.cadlag h,hz.cadlag h] with ω uy uz
  refine ⟨1,zero_le_one,fun s hs x => ?_⟩
  have hs' := Real.toNNReal_pos.mpr hs
  have he : leftEval (Y-Z) s.toNNReal ω = leftEval Y s.toNNReal ω - leftEval Z s.toNNReal ω := by
    rw [leftEval_eq_leftLim uy hs',leftEval_eq_leftLim uz hs']
    exact leftEval_eq_of_tendsto hs'
      ((uy.tendsto_nhdsLT_leftLim _).sub (uz.tendsto_nhdsLT_leftLim _))
  simp only [he,one_mul,Pi.sub_apply,Pi.mul_apply,← sub_mul,abs_mul]
  exact le_rfl

end SimpleRule
end LevyIntegration.Noise
