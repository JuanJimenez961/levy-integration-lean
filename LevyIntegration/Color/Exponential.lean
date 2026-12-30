module

public import LevyIntegration.Color.Process
public import LevyIntegration.StochasticExponential.PairSolution

@[expose] public section

/-! # The signed stochastic exponential in the original colored domain

The equation integrates the original field times the left limit. Its
continuous correction is computed with the completed transform.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

open Exponential

theorem lag_dominated (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (H : Field d Ω) (t : ℝ≥0) : PathDominated P (upTo t (lag d Y * H)) (upTo t H) := by
  filter_upwards [hy] with ω hω
  obtain ⟨C,_,hb⟩ := cadlag_bound (realPath_cadlag hω) (t:ℝ)
  refine ⟨C,fun y => ?_⟩
  by_cases h : 0 < y.1 ∧ y.1 ≤ (t:ℝ)
  · have hl : ‖leftLim (realPath Y ω) y.1‖ ≤ C := by
      apply le_of_tendsto ((realPath_cadlag hω).tendsto_nhdsLT_leftLim y.1).norm
      filter_upwards [Ioo_mem_nhdsLT h.1] with s hs
      exact hb s ⟨hs.1.le,hs.2.le.trans h.2⟩
    simp only [upTo,indicator,mem_ofPred_eq,h,and_self,ite_true,Pi.mul_apply,abs_mul,lag_eval hω h.1 y.2]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  · simp [upTo,indicator,h]

/-- The right-continuous equation driven by a Daniell simple rule. -/
structure SimpleRule.SolvesExponential (D : ξ.SimpleRule) (H : Field d Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : D.IsProcess (lag d Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

theorem SimpleRule.SolvesExponential.initial {D : ξ.SimpleRule} (hy : D.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, Y 0 ω = 1 := hy.equation.initial.mono fun _ h => sub_eq_zero.mp h

namespace GaussianWhite

theorem LocalColorLimit.lag_mul (hc : LocalColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) (ha : Adapted ξ.F Y)
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) :
    LocalColorLimit ξ κ (lag d Y * H) (lag d Y * G) :=
  hc.mul W hk hκ (lag_predictable ha) (fun _ _ _ _ => rfl) (lag_dominated hy H)

theorem LocalColorLimit.solves_iff (hc : LocalColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    (W.coloredRule a hk hκ).SolvesExponential H Y ↔ W.SolvesPairExponential (a • H) G Y := by
  constructor
  · intro hy
    have ha : Adapted ξ.F Y := by
      intro t
      simpa only [Pi.add_def,sub_add_cancel] using (original_adapted hk hκ hy.equation t).add
        (measurable_const (a := (1:ℝ)))
    have hr : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := by
      filter_upwards [original_cadlag hk hκ hy.equation
        (hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const)] with ω hω
      simpa only [comp_def,Pi.add_apply,id_eq,sub_add_cancel] using hω.continuous_comp
        (continuous_id.add (continuous_const (y := (1:ℝ))))
    refine ⟨?_,hy.right⟩
    rw [mul_smul_comm]
    exact ((hc.lag_mul W hk hκ ha hr).process_iff W a hk hκ).mp hy.equation
  · intro hy
    refine ⟨((hc.lag_mul W hk hκ hy.adapted hy.cadlag).process_iff W a hk hκ).mpr ?_,hy.right⟩
    rw [← mul_smul_comm]
    exact hy.equation

theorem exists_unique_original_doleansDade (W : ξ.GaussianWhite) (a : ℝ)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ξ.Predictable H)
    (ha : ξ.LocallyAdmissible (a • H)) (ht : LocallyTested ξ κ H) :
    ∃ G X, LocalColorLimit ξ κ H G ∧ (W.coloredRule a hk hκ).IsProcess H X ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (W.coloredRule a hk hκ).SolvesExponential H (pairExponential G X) ∧
      ∀ Y, (W.coloredRule a hk hκ).SolvesExponential H Y →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = pairExponential G X t ω := by
  obtain ⟨G,hg⟩ := W.exists_localColorLimit hk hκ hp ht
  obtain ⟨X,hx,hc,hs,hu⟩ := W.exists_unique_pair_doleansDade (hp.smul a) hg.target ha hg.finite
  exact ⟨G,X,hg,(hg.process_iff W a hk hκ).mpr hx,hc,(hg.solves_iff W a hk hκ).mpr hs,
    fun Y hy => hu Y ((hg.solves_iff W a hk hκ).mp hy)⟩

end GaussianWhite
end LevyIntegration.Noise
