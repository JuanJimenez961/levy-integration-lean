module

public import LevyIntegration.StochasticExponential.JumpEquation

@[expose] public section

/-! # Uniqueness for pure-jump Lévy drivers with arbitrary signed jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

open MixedBasis.SolvesExponential

theorem SolvesJumpExponential.unique (hy : ξ.SolvesJumpExponential H Y)
    (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = jumpExponential X t ω := by
  have hF (i : Bool) : ξ.Predictable (fields H Y i) := by
    cases i
    · exact hp
    exact (lag_predictable hy.adapted).mul hp
  have hV (i) : ξ.IsIntegralProcess (fields H Y i) (pair X Y i) := by
    cases i
    · exact hx
    exact hy.equation
  have hR (i) : ∀ᵐ ω ∂P, IsRightContinuous (fun t => pair X Y i t ω) := by
    cases i
    · exact hr
    exact hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const
  have hC := ae_all_iff.mpr fun i => (hV i).cadlag (hF i) (hR i)
  have hY : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) := by
    filter_upwards [hC] with ω hc
    have h : IsCadlag (fun t => Y t ω - 1) := hc true
    simpa only [comp_def,Pi.add_apply,id_eq,sub_add_cancel] using h.continuous_comp
      (continuous_id.add (continuous_const (y := (1:ℝ))))
  have hX := hx.cadlag hp hr
  have h₁ := reverseTest_smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg := gradientField_predictable hF (fun i => (hV i).adapted (hF i)) h₁
  have hz : ξ.IsIntegralProcess (gradientField (pair X Y) reverseTest (fields H Y))
      (fun _ _ => 0) := by
    intro t
    obtain ⟨_,hi⟩ := integral_exists (hg.upTo t) (gradient_admissible hF hV hR h₁ t)
    refine ⟨hi.1,hi.2.congr_right (hi.congr_ae ξ.isIntegral_zero (hg.upTo t)
      ξ.simpleField_zero.1 ?_)⟩
    have he : upTo t (0 : Field d Ω) = 0 := by funext z; simp [upTo]
    rw [← he]
    refine (upTo_congr_path ?_ t).symm
    filter_upwards [hX,hY] with ω hu hv
    exact fun _ hs x => pair_zero hu hv H hs x
  have hito := jump_ito_process hF hV hR reverseTest_smooth hz
    (ae_of_all _ fun _ => continuous_const.isRightContinuous)
  filter_upwards [hC,hX,hY,hx.initial,hy.equation.initial,hito,jumpVector_jumps hF hV hR,
    hx.squareJumps hp hr] with ω hc hu hv h₀ h₁ hi hj hs
  let V := vectorPath (pair X Y) ω
  have hw : IsCadlag V := vectorPath_cadlag hc
  have he : Y 0 ω = 1 := sub_eq_zero.mp h₁
  have hinit : reduced V 0 = 1 := by
    simp [V,reduced,reverseTest,vectorPath,pair,h₀,he]
  have hrev := reverse_decomposition (μ := volume) (D := fun _ _ _ => 0) hw (by simp) (by
    intro s hs
    unfold V
    rw [hj s hs true,hj s hs false,pair_left X hu hv hs]
    exact slice_linear H Y ω (ξ.N ω) s) (by
      intro t ht
      refine ⟨fun i j => by unfold hessianIntegrand; simp,?_⟩
      simpa [ChangeOfVariables,hessianIntegral,hessianIntegrand,realPath,V] using hi t ht)
  simp only [zero_div] at hrev
  have hz' : LocalDensity (fun _ => 0) := fun _ _ => integrableOn_zero
  have h := reverse_rule (hw.continuous_comp reverseTest_smooth.continuous)
    hinit hz' hs.factors hrev
  intro t
  have ht := h t t.property
  change reduced V t * Exponential.correction volume (fun _ => 0) t = jumpProduct X t ω at ht
  simp [Exponential.correction,Exponential.primitive,V,reduced,reverseTest,vectorPath,pair] at ht
  rw [jumpExponential,← ht,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem exists_unique_jump_exponential (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H) :
    ∃ X, ξ.IsIntegralProcess H X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ξ.SolvesJumpExponential H (jumpExponential X) ∧
      ∀ Y, ξ.SolvesJumpExponential H Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = jumpExponential X t ω := by
  obtain ⟨X,hx,_,hc⟩ := ha.exists_cadlag hp
  have hr := ae_of_all P fun ω => (hc ω).isRightContinuous
  exact ⟨X,hx,hc,hx.jump_equation hp hr,fun _ hy => hy.unique hx hp hr⟩

end LevyIntegration.Noise
