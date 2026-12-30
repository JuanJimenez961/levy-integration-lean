module

public import LevyIntegration.StochasticExponential.Weights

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

theorem SolvesExponential.initial (hy : B.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 1 := by
  filter_upwards [hy.equation.initial] with ω hω
  exact sub_eq_zero.mp hω

theorem SolvesExponential.adapted (hy : B.SolvesExponential H Y) :
    Adapted ξ.F Y := by
  intro t
  simpa only [Pi.add_def,sub_add_cancel] using (hy.equation.adapted t).add
    (measurable_const (a := (1:ℝ)))

theorem SolvesExponential.cadlag (hy : B.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := by
  filter_upwards [hy.equation.cadlag
    (hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const)] with ω hω
  simpa only [comp_def,Pi.add_apply,id_eq,sub_add_cancel] using hω.continuous_comp
    (continuous_id.add (continuous_const (y := (1:ℝ))))

private def expField (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :=
  gradientField (fun _ : Unit => X) direct (fun _ => H)

private theorem exp_driver (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ R, B.IsProcess (expField H X) R ∧
      ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
        (fun s => -B.halfDensity H ω s) (residual (realPath X ω)) := by
  obtain ⟨R,hR,_,_,h⟩ := exists_ito_process (V := fun _ : Unit => X)
    (F := fun _ => H) (fun _ => hx) (fun _ => hr) direct_smooth
  refine ⟨R,hR,?_⟩
  filter_upwards [h,hx.cadlag hr,hR.initial] with ω hi hc h₀
  have hv := vectorPath_cadlag (V := fun _ : Unit => X) (ω := ω) (fun _ => hc)
  exact direct_decomposition hv (by simp [realPath,h₀]) (fun t ht => (hi t ht).2)

private theorem exp_sums (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) {R : ℝ≥0 → Ω → ℝ}
    (hR : B.IsProcess (expField H X) R)
    (hj : ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
      (fun s => -B.halfDensity H ω s) (residual (realPath X ω))) :
    B.IsProcess (lag d (B.multiplier H X) * expField H X)
      (fun t ω => B.stochasticExponential H X t ω - 1) := by
  have ha := hx.multiplier_adapted hr
  have hc := hx.multiplier_cadlag hr
  refine ⟨(lag_predictable ha).mul hR.predictable,fun t => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,upTo_initial]
    apply B.integral_zero.congr
    filter_upwards [hx.initial] with ω hω
    have hbr : bracket (B.σ • H) (B.σ • H) 0 ω = 0 := by
      simp [bracket,upTo_initial]
    simp [stochasticExponential,multiplier,jumpProduct,hbr,hω]
  suffices h : B.IsIntegral
      (upTo (t:ℝ).toNNReal (lag d (B.multiplier H X) * expField H X))
      (fun ω => B.stochasticExponential H X t ω - 1) by
    rwa [Real.toNNReal_coe] at h
  apply hR.integral_of_sums ha hc (show 0 < (t:ℝ) from ht)
  filter_upwards [hx.cadlag hr,hx.initial,hx.correction,hx.squareJumps hr,hj]
    with ω hu h₀ ha' hs h
  have hl := forward_rule (realPath_cadlag hu) (by simp [realPath,h₀]) ha'.1 hs h
    (show 0 < (t:ℝ) from ht)
  have he : B.stochasticExponential H X t ω = realPath (B.multiplier H X) ω t *
      growth (realPath X ω) t := by simp [stochasticExponential,realPath,growth]
  rw [he,ha'.2]
  exact hl

/-- Existence for the signed product, including jumps through or to zero.
There is no square-integrability condition on the large jumps. -/
theorem IsProcess.doleansDade_equation (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.SolvesExponential H (B.stochasticExponential H X) := by
  have hy := hx.exponential_cadlag hr
  have ha := hx.exponential_adapted hr
  obtain ⟨R,hR,hj⟩ := exp_driver hx hr
  refine ⟨(exp_sums hx hr hR hj).congr_field ((lag_predictable ha).mul hx.predictable)
    (hx.weight_local ha hy) ?_,hy.mono fun _ h => h.isRightContinuous⟩
  filter_upwards [hx.multiplier_cadlag hr,hx.cadlag hr,hy] with ω hk hu hv
  intro s hs x
  have hl : leftLim (realPath (B.stochasticExponential H X) ω) s =
      leftLim (realPath (B.multiplier H X) ω) s * Real.exp (leftLim (realPath X ω) s) :=
    leftLim_eq_of_tendsto (((realPath_cadlag hk).tendsto_nhdsLT_leftLim s).mul
      ((Real.continuous_exp.tendsto _).comp ((realPath_cadlag hu).tendsto_nhdsLT_leftLim s)))
  simp only [Pi.mul_apply,lag_eval hk hs,lag_eval hv hs,hl,expField,gradientField,
    direct_derivative,leftEval_eq_leftLim hu (Real.toNNReal_pos.mpr hs),realPath_left hu hs,
    mul_assoc]

end MixedBasis
end LevyIntegration.Noise
