module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section

/-! # Canonical isonormal coordinates from Gaussian finite-dimensional laws

The Gram matrix is allowed to be singular. Kolmogorov extension gives
one probability space for every deterministic test, without choosing
a countable set of tests or imposing pointwise sample linearity.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace LevyIntegration.Source.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical

def gram (I : Finset E) := Matrix.gram ℝ (fun x : I => (x:E))

theorem gram_psd (I : Finset E) : (gram I).PosSemidef :=
  Matrix.posSemidef_gram ℝ _

def marginal (I : Finset E) : Measure (I → ℝ) :=
  (multivariateGaussian 0 (gram I)).map WithLp.ofLp

instance marginal_gaussian (I : Finset E) : IsGaussian (marginal I) := by
  change IsGaussian ((multivariateGaussian 0 (gram I)).map (EuclideanSpace.equiv I ℝ))
  infer_instance

theorem to_pi (I : Finset E) : MeasurePreserving WithLp.ofLp
    (multivariateGaussian 0 (gram I)) (marginal I) :=
  ⟨by fun_prop,rfl⟩

theorem consistent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsProjectiveMeasureFamily (α := fun _ : E => ℝ) marginal := by
  intro I J h
  have hr := measurePreserving_restrict₂_multivariateGaussian (μ := 0) (gram_psd I) h
  have h' : MeasurePreserving (EuclideanSpace.restrict₂ h)
      (multivariateGaussian 0 (gram I)) (multivariateGaussian 0 (gram J)) := hr
  have hl := ((to_pi J).comp h').map_eq
  nth_rw 2 [marginal]
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : E => ℝ) h) (to_pi I).measurable]
  exact hl.symm

variable (E) in
def law : Measure (E → ℝ) := projectiveLimit marginal (consistent E)

instance probability : IsProbabilityMeasure (law E) := by
  unfold law
  infer_instance

theorem restrict_law (I : Finset E) :
    HasLaw (Finset.restrict (π := fun _ => ℝ) I) (marginal I) (law E) :=
  ⟨I.measurable_restrict.aemeasurable,isProjectiveLimit_projectiveLimit (consistent E) I⟩

def coord (x : E) (ω : E → ℝ) : ℝ := ω x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_coord (x : E) : Measurable (coord x) := measurable_pi_apply x

theorem process (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsGaussianProcess coord (law E) := by
  refine ⟨fun I => ⟨(restrict_law I).aemeasurable,?_⟩⟩
  change IsGaussian ((law E).map (Finset.restrict (π := fun _ => ℝ) I))
  rw [(restrict_law I).map_eq]
  infer_instance

theorem coord_law (x : E) : HasLaw (coord x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) (law E) := by
  let I : Finset E := {x}
  let i : I := ⟨x,by simp [I]⟩
  have h := measurePreserving_eval_multivariateGaussian (μ := 0) (i := i) (gram_psd I)
  have he : gram I i i = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  rw [he] at h
  have hm : MeasurePreserving (fun y => y i) (marginal I)
      (gaussianReal 0 (‖x‖ ^ 2).toNNReal) := by
    refine ⟨measurable_pi_apply _,?_⟩
    rw [marginal,Measure.map_map (measurable_pi_apply _) (to_pi I).measurable]
    exact h.map_eq
  exact hm.hasLaw.comp (restrict_law I)

theorem covariance_coord (x y : E) :
    cov[coord x, coord y; law E] = ⟪x,y⟫ := by
  let I : Finset E := {x,y}
  let i : I := ⟨x,by simp [I]⟩
  let j : I := ⟨y,by simp [I]⟩
  have h₁ := (measurable_pi_apply (X := fun _ : I => ℝ) i)
  have h₂ := (measurable_pi_apply (X := fun _ : I => ℝ) j)
  exact ((restrict_law I).covariance_fun_comp h₁.aemeasurable h₂.aemeasurable).trans
    (((to_pi I).hasLaw.covariance_fun_comp h₁.aemeasurable h₂.aemeasurable).symm.trans
      (covariance_eval_multivariateGaussian (μ := 0) (gram_psd I) i j))

end LevyIntegration.Source.Gaussian
