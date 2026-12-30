module

public import LevyIntegration.Law.CountLaw
public import LevyIntegration.Source.Discrete

@[expose] public section

/-! # The characteristic functional of a Poisson random measure

We use the measurable space of measures itself as the sample space.
The first moment is a measure equality, so it also controls unbounded
nonnegative tests and ensures existence of the sample integrals.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

def exponent (f : E → ℝ) (x : E) : ℂ := phase 1 (f x) - 1

structure Spec (μ : Measure E) (P : Measure (Measure E)) : Prop where
  probability : IsProbabilityMeasure P
  mean : P.join = μ
  functional : ∀ f : E → ℝ, Measurable f → Integrable f μ →
    (∫ M, phase 1 (∫ x, f x ∂M) ∂P) = Complex.exp (∫ x, exponent f x ∂μ)

theorem exponent_norm (x : ℝ) : ‖phase 1 x - 1‖ ≤ ‖x‖ := by
  simp only [phase,mul_one,mul_comm (x:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
  linarith

theorem exponent_integrable (hi : Integrable f μ) : Integrable (exponent f) μ :=
  hi.norm.mono' (((phase_continuous 1).comp_aestronglyMeasurable hi.aestronglyMeasurable).sub
    aestronglyMeasurable_const) (ae_of_all _ fun x => exponent_norm (f x))

theorem measurable_sample (hf : Measurable f) :
    Measurable (fun M : Measure E => ∫ x, f x ∂M) := by
  let S := {M : Measure E | (∫⁻ x, ‖f x‖ₑ ∂M) < ∞}
  have hS : MeasurableSet S := measurableSet_lt (Measure.measurable_lintegral hf.eNorm)
    measurable_const
  have h := ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.sub
    (Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal).indicator hS
  convert h using 1
  funext M
  symm
  by_cases hM : M ∈ S
  · rw [indicator_of_mem hM]
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (show Integrable f M from ⟨hf.aestronglyMeasurable,hM⟩)).symm
  · rw [indicator_of_notMem hM,integral_undef (fun h => hM h.2)]

theorem sample_integrable (hm : P.join = μ) (hf : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ M ∂P, Integrable f M := by
  have h := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm,← hm,Measure.lintegral_join hf.eNorm.aemeasurable] at h
  filter_upwards [ae_lt_top (Measure.measurable_lintegral hf.eNorm) h.ne] with M hM
  exact ⟨hf.aestronglyMeasurable,hM⟩

theorem Spec.finite (h : Spec μ P) (hb : MeasurableSet B) (hf : μ B ≠ ∞) :
    ∀ᵐ M ∂P, M B ≠ ∞ := by
  rw [← h.mean,Measure.join_apply hb] at hf
  exact (ae_lt_top (Measure.measurable_coe hb) hf).mono fun _ he => he.ne

theorem integrable_phase [IsFiniteMeasure P] (hf : Measurable f) :
    Integrable (fun M => phase 1 (∫ x, f x ∂M)) P := by
  refine Integrable.of_bound (((phase_continuous 1).measurable.comp
    (measurable_sample hf)).aestronglyMeasurable) 1 ?_
  exact ae_of_all _ fun _ => (norm_phase _ _).le

end LevyIntegration.Source.Poisson
