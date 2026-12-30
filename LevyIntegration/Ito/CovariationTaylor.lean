module

public import LevyIntegration.Ito.JumpRemainder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

@[expose] public section

/-! # Uniform second-order Taylor estimate for vector-valued increments

The estimate is local in the state. Only continuity of the Hessian is
needed, since the error is measured relative to the squared step length.
-/

open MeasureTheory Set Filter Function Metric
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E}

abbrev BilinearForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def hessian (f : E → ℝ) : E → BilinearForm E := fderiv ℝ (fderiv ℝ f)

/-- First-order remainder expressed using both endpoints. -/
def nonlinear (f : E → ℝ) (x y : E) := f y - f x - fderiv ℝ f x (y - x)

/-- Second-order remainder, also used on jump intervals. -/
def secondError (f : E → ℝ) (x y : E) :=
  nonlinear f x y - hessian f x (y - x) (y - x) / 2

theorem continuous_hessian (hf : ContDiff ℝ 2 f) : Continuous (hessian f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

theorem continuous_secondError (hf : ContDiff ℝ 2 f) :
    Continuous (uncurry (secondError f)) := by
  have hc := continuous_hessian hf
  have hd := hf.continuous_fderiv (by norm_num)
  have h := hf.continuous
  unfold uncurry secondError nonlinear
  fun_prop

theorem secondError_bound (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc (0:ℝ) 1,
      ‖hessian f (x + t • (y - x)) - hessian f x‖ ≤ ε) :
    ‖secondError f x y‖ ≤ ε * ‖y - x‖ ^ 2 := by
  let v := y - x
  let z : ℝ → E := fun t => x + t • v
  let A := fderiv ℝ f x v
  let B := hessian f x v v
  let g := fun t : ℝ => f (z t) - t*A - t*t/2*B
  let g' := fun t : ℝ => fderiv ℝ f (z t) v - A - t*B
  have hz (t) : HasDerivAt z v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hg (t) : HasDerivAt g (g' t) t := by
    have h := ((hf.differentiable (by norm_num) (z t)).hasFDerivAt.comp_hasDerivAt t (hz t))
    have hp := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).mul_const B
    convert (h.sub ((hasDerivAt_id' t).mul_const A)).sub hp using 1
    · rfl
    · dsimp [g']
      ring
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hgp (t) : HasDerivAt g' ((hessian f (z t) - hessian f x) v v) t := by
    have h := (hd.differentiable (by norm_num) (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
    have hv := h.clm_apply (hasDerivAt_const t v)
    convert (hv.sub_const A).sub ((hasDerivAt_id' t).mul_const B) using 1
    · rfl
    · simp [hessian,B]
  have hgp_bound (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖(hessian f (z t) - hessian f x) v v‖ ≤ ε * ‖v‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact ((hessian f (z t) - hessian f x).le_opNorm₂ v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb t ht)
        (norm_nonneg _)) (norm_nonneg _))
  have hg_bound (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖g' t‖ ≤ ε * ‖v‖ ^ 2 := by
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hgp u).hasDerivWithinAt) hgp_bound (left_mem_Icc.mpr zero_le_one) ht
    rw [show g' 0 = 0 by simp [g',z,A],sub_zero,sub_zero,Real.norm_eq_abs t,
      abs_of_nonneg ht.1] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hg1 := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hg u).hasDerivWithinAt) hg_bound (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  rw [show g 1 - g 0 = secondError f x y by
    simp only [g,z,A,B,v,one_smul,zero_smul,add_zero,add_sub_cancel,secondError,nonlinear]
    ring,sub_zero,norm_one,mul_one] at hg1
  exact hg1

theorem secondError_uniform [ProperSpace E] (hf : ContDiff ℝ 2 f) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖y - x‖ < δ → ‖secondError f x y‖ ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨δ,hδ,hu⟩ := (uniformContinuousOn_iff (f := hessian f)).mp
    ((isCompact_closedBall (0:E) R).uniformContinuousOn_of_continuous
      (continuous_hessian hf).continuousOn) ε hε
  refine ⟨δ,hδ,fun x y hx hy hxy => secondError_bound hf hε.le fun t ht => ?_⟩
  have hseg : x + t • (y-x) ∈ segment ℝ x y := by
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
    module
  have hx' : x ∈ closedBall (0:E) R := by simpa using hx
  have hy' : y ∈ closedBall (0:E) R := by simpa using hy
  have hz := (convex_closedBall (0:E) R).segment_subset hx' hy' hseg
  have hd : dist (x + t • (y-x)) x < δ := by
    rw [dist_eq_norm]
    exact (norm_sub_le_of_mem_segment hseg).trans_lt hxy
  exact (dist_eq_norm (hessian f (x + t • (y-x))) (hessian f x)).symm.le.trans
    (hu _ hz _ hx' hd).le

theorem secondError_growth [ProperSpace E] (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖secondError f x y‖ ≤ C * ‖y-x‖ ^ 2 := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn (f := hessian f)
    (continuous_hessian hf).continuousOn
  refine ⟨max (B+B) 0,le_max_right _ _,fun x y hx hy =>
    secondError_bound hf (le_max_right _ _) fun t ht => ?_⟩
  have hseg : x + t • (y-x) ∈ segment ℝ x y := by
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
    module
  have hx' : x ∈ closedBall (0:E) R := by simpa using hx
  have hy' : y ∈ closedBall (0:E) R := by simpa using hy
  have hz := (convex_closedBall (0:E) R).segment_subset hx' hy' hseg
  exact (norm_sub_le _ _).trans ((add_le_add (hB _ hz) (hB _ hx')).trans (le_max_left _ _))

end LevyIntegration.Ito
