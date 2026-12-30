module

public import LevyIntegration.Inhomogeneous.Law

@[expose] public section

/-! # Joint characteristic functions for finite families -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ξ.ν}
open WithLp

variable {ι : Type*} {F : ι → ST d → ℝ} {U : ι → Ω → ℝ}

theorem weighted_sum [Fintype ι]
    (h : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i)) (a : ι → ℝ) :
    (L.model W).IsIntegral (deterministic (fun y => ∑ i, a i * F i y))
      (fun ω => ∑ i, a i * U i ω) := by
  have he : deterministic (Ω := Ω) (fun y => ∑ i, a i * F i y) =
      ∑ i, a i • deterministic (F i) := by
    funext z
    simp [deterministic,Finset.sum_apply]
  rw [he]
  simpa only [Pi.smul_def,smul_eq_mul,Finset.sum_fn] using
    (L.model W).laws.finset_sum Finset.univ (fun i => (h i).smul (a i))

/-- The joint characteristic function. Supports are allowed to overlap. -/
theorem charFun_pi [Fintype ι]
    (h : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i)) (hm : ∀ i, Measurable (F i))
    (a : EuclideanSpace ℝ ι) :
    MeasureTheory.charFun (P.map (fun ω => toLp 2 (U · ω))) a =
      Complex.exp (L.logCharacteristic (fun y => ∑ i, a i * F i y) 1) := by
  have hu := fun i => (h i).measurable
  have hx := weighted_sum h a
  have hv : AEMeasurable (fun ω => toLp 2 (U · ω)) P := by fun_prop
  rw [← charFun hx (by fun_prop),charFun_apply,charFun_apply,
    integral_map hv (by fun_prop),integral_map hx.measurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with ω
  simp [PiLp.inner_apply,mul_comm]

end LevyKernel
end LevyIntegration
