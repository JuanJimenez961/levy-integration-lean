module

public import LevyIntegration.StochasticExponential.Rule

@[expose] public section

/-! # The two smooth test functions for the stochastic exponential -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

def direct (x : Unit → ℝ) := Real.exp (x ())

theorem direct_smooth : ContDiff ℝ 2 direct := by
  unfold direct
  fun_prop

theorem direct_derivative (x v : Unit → ℝ) :
    fderiv ℝ direct x v = Real.exp (x ()) * v () := by
  unfold direct
  rw [((hasFDerivAt_apply () x).exp).fderiv]
  rfl

theorem direct_hessian (x v w : Unit → ℝ) :
    hessian direct x v w = Real.exp (x ()) * v () * w () := by
  let a : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have h : fderiv ℝ direct = fun x => Real.exp (x ()) • a :=
    funext fun x => (hasFDerivAt_apply () x).exp.fderiv
  rw [hessian,h,((hasFDerivAt_apply () x).exp.smul_const a).fderiv]
  rfl

/-- For driver coordinate false and solution-minus-one coordinate true. -/
def reverseTest (x : Bool → ℝ) := (1 + x true) * Real.exp (-x false)

theorem reverseTest_smooth : ContDiff ℝ 2 reverseTest := by
  unfold reverseTest
  fun_prop

private def a : (Bool → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj false
private def b : (Bool → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj true

private theorem reverse_hasFDerivAt (x : Bool → ℝ) :
    HasFDerivAt reverseTest (reverseTest x • (-a) + Real.exp (-x false) • b) x := by
  have h := ((hasFDerivAt_apply true x).const_add (1:ℝ)).mul
    (hasFDerivAt_apply false x).neg.exp
  rw [smul_smul] at h
  exact h

theorem reverse_derivative (x v : Bool → ℝ) :
    fderiv ℝ reverseTest x v = Real.exp (-x false) * (v true - (1 + x true) * v false) := by
  rw [(reverse_hasFDerivAt x).fderiv]
  simp only [a,b,reverseTest,add_apply,smul_apply,
    neg_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  ring

theorem reverse_hessian (x v w : Bool → ℝ) :
    hessian reverseTest x v w = Real.exp (-x false) *
      ((1 + x true) * v false * w false - v true * w false - v false * w true) := by
  have h : fderiv ℝ reverseTest = fun x => reverseTest x • (-a) + Real.exp (-x false) • b :=
    funext fun x => (reverse_hasFDerivAt x).fderiv
  have hh := ((reverse_hasFDerivAt x).smul_const (-a)).add
    ((hasFDerivAt_apply false x).neg.exp.smul_const b)
  have he : fderiv ℝ reverseTest = (fun y => reverseTest y • (-a)) +
      (fun y => Real.exp ((-fun z : Bool → ℝ => z false) y) • b) := h
  rw [hessian,he,hh.fderiv]
  simp only [a,b,reverseTest,add_apply,smul_apply,
    neg_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply,Pi.neg_apply]
  ring

theorem reverse_residual (x y : Bool → ℝ)
    (h : y true - x true = (1 + x true) * (y false - x false)) :
    reverseTest y - reverseTest x - fderiv ℝ reverseTest x (y - x) =
      reverseTest x * (ddFactor (y false - x false) - 1) := by
  rw [reverse_derivative,Pi.sub_apply,Pi.sub_apply,h,sub_self,mul_zero,sub_zero]
  have he : Real.exp (-x false) * Real.exp (-(y false - x false)) =
      Real.exp (-y false) := by
    rw [← Real.exp_add,show -x false + -(y false - x false) = -y false by ring]
  unfold reverseTest ddFactor
  linear_combination Real.exp (-y false) * h - (1 + x true) * (1 + (y false - x false)) * he

end LevyIntegration.Exponential
