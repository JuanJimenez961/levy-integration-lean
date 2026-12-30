module

public import LevyIntegration.Source.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-! # Linearity and isometry of the Gaussian coordinates in L² -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace LevyIntegration.Source.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → E → ℝ}

theorem coord_memLp (x : E) : MemLp (coord x) 2 (law E) :=
  ((process E).hasGaussianLaw_eval x).memLp_two

theorem coord_inner (x y : E) :
    (∫ ω, ⟪coord x ω,coord y ω⟫ ∂law E) = ⟪x,y⟫ := by
  have h := covariance_coord x y
  rw [covariance_eq_sub (coord_memLp x) (coord_memLp y),(coord_law x).integral_eq,
    integral_id_gaussianReal,zero_mul,sub_zero] at h
  simpa only [Pi.mul_apply,Real.inner_apply,mul_comm] using h

/-- A realization on any probability space carrying the canonical law. -/
def value (hZ : MeasurePreserving Z P (law E)) (x : E) : Lp ℝ 2 P :=
  ((coord_memLp x).comp_measurePreserving hZ).toLp (coord x ∘ Z)

theorem value_ae (hZ : MeasurePreserving Z P (law E)) (x : E) :
    value hZ x =ᵐ[P] fun ω => Z ω x :=
  MemLp.coeFn_toLp _

theorem value_inner (hZ : MeasurePreserving Z P (law E)) (x y : E) :
    ⟪value hZ x,value hZ y⟫ = ⟪x,y⟫ := by
  rw [L2.inner_def,← coord_inner]
  let f := fun ω => ⟪coord x ω,coord y ω⟫
  have hm : Measurable f := by
    simp only [f,Real.inner_apply]
    exact (measurable_coord x).mul (measurable_coord y)
  change _ = ∫ ω, f ω ∂law E
  have he := integral_map (μ := P) hZ.measurable.aemeasurable (f := f) hm.aestronglyMeasurable
  rw [hZ.map_eq] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [value_ae hZ x,value_ae hZ y] with ω hx hy
  rw [hx,hy]
  rfl

def linear (hZ : MeasurePreserving Z P (law E)) : E →ₗ[ℝ] Lp ℝ 2 P where
  toFun := value hZ
  map_add' x y := by
    rw [← sub_eq_zero,← @inner_self_eq_zero ℝ]
    simp only [inner_sub_right,inner_sub_left,inner_add_right,inner_add_left,value_inner]
    ring
  map_smul' c x := by
    rw [RingHom.id_apply,← sub_eq_zero,← @inner_self_eq_zero ℝ]
    simp only [inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left,
      value_inner]
    ring

def operator (hZ : MeasurePreserving Z P (law E)) : E →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (linear hZ).isometryOfInner (value_inner hZ)

theorem operator_ae (hZ : MeasurePreserving Z P (law E)) (x : E) :
    operator hZ x =ᵐ[P] fun ω => Z ω x := value_ae hZ x

theorem operator_law (hZ : MeasurePreserving Z P (law E)) (x : E) :
    P.map (operator hZ x) = gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
  rw [Measure.map_congr (operator_ae hZ x)]
  exact ((coord_law x).comp hZ.hasLaw).map_eq

end LevyIntegration.Source.Gaussian
