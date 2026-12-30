module

public import LevyIntegration.StochasticExponential.PairWeights

@[expose] public section

/-! # The signed equation with different jump and Gaussian fields -/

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

/-- A right-continuous solution of Y = 1 + (Y₋ H) ⋅ J + (Y₋ G) ⋅ W. This uses the full
Daniell integral. Adaptedness, the initial value and càdlàg paths follow. -/
structure SolvesPairExponential (W : ξ.GaussianWhite) (H G : Field d Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : W.PairProcess (lag d Y * H) (lag d Y * G) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

theorem SolvesPairExponential.initial (hy : W.SolvesPairExponential H G Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 1 := by
  filter_upwards [hy.equation.zero] with ω hω
  exact sub_eq_zero.mp hω

theorem SolvesPairExponential.adapted (hy : W.SolvesPairExponential H G Y) :
    Adapted ξ.F Y := by
  intro t
  simpa only [Pi.add_def,sub_add_cancel] using (hy.equation.adapted t).add
    (measurable_const (a := (1:ℝ)))

theorem SolvesPairExponential.cadlag (hy : W.SolvesPairExponential H G Y) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := by
  filter_upwards [hy.equation.cadlag
    (hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const)] with ω hω
  simpa only [comp_def,Pi.add_apply,id_eq,sub_add_cancel] using hω.continuous_comp
    (continuous_id.add (continuous_const (y := (1:ℝ))))

private def expField (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :=
  gradientField (fun _ : Unit => X) direct (fun _ => H)

private theorem exp_driver (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ R, W.PairProcess (expField H X) (expField G X) R ∧
      ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
        (fun s => -pairHalfDensity G ω s) (residual (realPath X ω)) := by
  obtain ⟨R,hR,_,h⟩ := exists_pair_ito (V := fun _ : Unit => X)
    (F := fun _ => H) (L := fun _ => G) (fun _ => hx) (fun _ => hr) direct_smooth
  refine ⟨R,hR,?_⟩
  filter_upwards [h,hx.cadlag hr,hR.zero] with ω hi hc h₀
  have hv := vectorPath_cadlag (V := fun _ : Unit => X) (ω := ω) (fun _ => hc)
  exact direct_decomposition hv (by simp [realPath,h₀]) (fun t ht => (hi t ht).2)

private theorem exp_sums (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) {R : ℝ≥0 → Ω → ℝ}
    (hR : W.PairProcess (expField H X) (expField G X) R)
    (hj : ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
      (fun s => -pairHalfDensity G ω s) (residual (realPath X ω))) :
    W.PairProcess (lag d (pairMultiplier G X) * expField H X)
      (lag d (pairMultiplier G X) * expField G X)
      (fun t ω => pairExponential G X t ω - 1) := by
  have ha := hx.multiplier_adapted hr
  have hc := hx.multiplier_cadlag hr
  refine ⟨(lag_predictable ha).mul hR.jumpField,(lag_predictable ha).mul hR.gaussianField,
    fun t => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,upTo_initial,upTo_initial]
    apply W.pair_zero.congr
    filter_upwards [hx.zero] with ω hω
    have hbr : bracket G G 0 ω = 0 := by
      simp [bracket,upTo_initial]
    simp [pairExponential,pairMultiplier,jumpProduct,hbr,hω]
  suffices h : W.PairIntegral
      (upTo (t:ℝ).toNNReal (lag d (pairMultiplier G X) * expField H X))
      (upTo (t:ℝ).toNNReal (lag d (pairMultiplier G X) * expField G X))
      (fun ω => pairExponential G X t ω - 1) by
    rwa [Real.toNNReal_coe] at h
  apply hR.integral_of_sums ha hc (show 0 < (t:ℝ) from ht)
  filter_upwards [hx.cadlag hr,hx.zero,hx.correction,hx.squareJumps hr,hj]
    with ω hu h₀ ha' hs h
  have hl := forward_rule (realPath_cadlag hu) (by simp [realPath,h₀]) ha'.1 hs h
    (show 0 < (t:ℝ) from ht)
  have he : pairExponential G X t ω = realPath (pairMultiplier G X) ω t *
      growth (realPath X ω) t := by simp [pairExponential,realPath,growth]
  rw [he,ha'.2]
  exact hl

/-- Existence for the signed product, including jumps through or to zero.
There is no square-integrability condition on the large jumps. -/
theorem PairProcess.doleansDade_equation (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.SolvesPairExponential H G (pairExponential G X) := by
  have hy := hx.exponential_cadlag hr
  have ha := hx.exponential_adapted hr
  obtain ⟨R,hR,hj⟩ := exp_driver hx hr
  refine ⟨(exp_sums hx hr hR hj).congr_fields ((lag_predictable ha).mul hx.jumpField)
    ((lag_predictable ha).mul hx.gaussianField) ?_,hy.mono fun _ h => h.isRightContinuous⟩
  filter_upwards [hx.multiplier_cadlag hr,hx.cadlag hr] with ω hk hu
  exact fun _ hs x => ⟨lag_exp hk hu H hs x,lag_exp hk hu G hs x⟩

end GaussianWhite
end LevyIntegration.Noise
