module

public import LevyIntegration.StochasticExponential.WhiteEquation

@[expose] public section

/-! # Uniqueness of the Gaussian exponential up to indistinguishability -/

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

open MixedBasis.SolvesExponential

theorem SolvesExponential.adapted (hy : W.SolvesExponential H Y) : Adapted ξ.F Y := by
  intro t
  simpa only [Pi.add_def,sub_add_cancel] using (hy.equation.adapted t).add
    (measurable_const (a := (1:ℝ)))

theorem SolvesExponential.continuous (hy : W.SolvesExponential H Y) :
    ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
  filter_upwards [hy.equation.continuous
    (hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const)] with ω hc
  simpa only [Pi.add_def,sub_add_cancel] using hc.add (continuous_const (y := (1:ℝ)))

theorem SolvesExponential.unique (hy : W.SolvesExponential H Y) (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = exponential H X t ω := by
  have hV (i) : W.IsProcess (fields H Y i) (pair X Y i) := by
    cases i
    · exact hx
    exact hy.equation
  have hR (i) : ∀ᵐ ω ∂P, IsRightContinuous (fun t => pair X Y i t ω) := by
    cases i
    · exact hr
    exact hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const
  have hX := hx.continuous hr
  have h₁ := reverseTest_smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg := gradientField_predictable (fun i => (hV i).predictable) (fun i => (hV i).adapted) h₁
  have hz : W.IsProcess (gradientField (pair X Y) reverseTest (fields H Y))
      (fun _ _ => 0) := by
    refine ⟨hg,fun t => ?_⟩
    obtain ⟨_,hi⟩ := W.exists_local (hg.upTo t) (gradient_finite hV hR h₁ t)
    refine hi.congr (hi.congr_ae W.integral_zero.localIntegral ?_)
    have he : upTo t (0 : Field d Ω) = 0 := by funext z; simp [upTo]
    rw [← he]
    refine (upTo_congr_path ?_ t).symm
    filter_upwards [hX,hy.continuous] with ω hu hv
    exact fun _ hs x => MixedBasis.SolvesExponential.pair_zero hu.isCadlag hv.isCadlag H hs x
  have hito := ito_process hV hR reverseTest_smooth hz
    (ae_of_all _ fun _ => continuous_const.isRightContinuous)
  filter_upwards [vectorPath_continuous hV hR,hX,hy.continuous,hx.zero,hy.equation.zero,hito,
    primitive_density hx.predictable hx.finite] with ω hc hu hv h₀ h₁ hi hd
  let V := vectorPath (pair X Y) ω
  let D := covariationDensity (fields H Y) ω
  have he : Y 0 ω = 1 := sub_eq_zero.mp h₁
  have hinit : reduced V 0 = 1 := by
    simp [V,reduced,reverseTest,vectorPath,pair,show X 0 ω = 0 from h₀,he]
  have hrev := reverse_decomposition (D := D) hc.isCadlag (by
    intro s hs
    rw [pair_left X hu.isCadlag hv.isCadlag hs]
    simp only [D,covariationDensity,density,fields,Bool.false_eq_true,ite_false,ite_true,
      Pi.mul_apply,← integral_const_mul]
    constructor <;> apply integral_congr_ae <;> refine ae_of_all _ fun x => ?_
    all_goals
      change _ = leftEval Y s.toNNReal ω * _
      simp only [lag,leftWeight]
      ring) (by
    intro s _
    rw [leftLim_eq_of_tendsto (hc.continuousWithinAt (s := Iio s) (x := s)).tendsto]
    simp) (by
      intro t ht
      exact ⟨(hi t ht).1,continuous_change hc (hi t ht).2⟩)
  obtain ⟨hs,hp⟩ := no_factors (show Continuous (realPath X ω) from
    hu.comp continuous_real_toNNReal)
  have h := reverse_rule (hc.isCadlag.continuous_comp reverseTest_smooth.continuous)
    hinit hd.1 hs.factors hrev
  intro t
  have ht := h t t.property
  change reduced V t * Exponential.correction volume (fun s => density H H ω s / 2) t =
    product (factors (realPath X ω)) t at ht
  rw [hp,Exponential.correction,hd.2] at ht
  simp only [V,reduced,reverseTest,vectorPath,pair,Bool.false_eq_true,ite_false,ite_true,
    Real.toNNReal_coe,add_sub_cancel,realPath,mul_assoc,← Real.exp_add] at ht
  rw [exponential_eq,← mul_inv_eq_one₀ (Real.exp_ne_zero _),← Real.exp_neg,neg_sub,
    sub_eq_add_neg,add_comm]
  exact ht

theorem exists_unique_exponential (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) :
    ∃ X, W.IsProcess H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      W.SolvesExponential H (exponential H X) ∧
      ∀ Y, W.SolvesExponential H Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = exponential H X t ω := by
  obtain ⟨X,hx,_,_,hc⟩ := W.exists_continuous hp he
  have hr := ae_of_all P fun ω => (hc ω).isRightContinuous
  exact ⟨X,hx,hc,hx.exponential_equation hr,fun _ hy => hy.unique hx hr⟩

end GaussianWhite
end LevyIntegration.Noise
