module

public import LevyIntegration.Poisson.Functional
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import all LevyIntegration.Noise

@[expose] public section

/-! # Sampling an independent finite cloud of random size -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

def sample (n : ℕ) (x : Fin n → E) : Measure E := ∑ i, Measure.dirac (x i)

theorem sample_measurable (n : ℕ) : Measurable (sample (E := E) n) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [sample,sum_apply,Measure.dirac_apply' _ hS]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_one.indicator hS).comp (measurable_pi_apply i)

theorem sample_integral (hf : Measurable f) {n : ℕ} (x : Fin n → E) :
    (∫ y, f y ∂sample n x) = ∑ i, f (x i) := by
  unfold sample
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac' hf.stronglyMeasurable (by finiteness))]
  exact Finset.sum_congr rfl fun _ _ => integral_dirac' f _ hf.stronglyMeasurable

def cloud (Q : Measure E) (n : ℕ) : Measure (Measure E) :=
  (Measure.pi (fun _ : Fin n => Q)).map (sample n)

variable (Q : Measure E) [IsProbabilityMeasure Q] (r : ℝ≥0)

instance cloud_probability (n : ℕ) : IsProbabilityMeasure (cloud Q n) := by
  constructor
  rw [cloud,Measure.map_apply (sample_measurable _) MeasurableSet.univ,preimage_univ,measure_univ]

theorem cloud_mean (n : ℕ) (hb : MeasurableSet B) :
    (∫⁻ M, M B ∂cloud Q n) = n * Q B := by
  rw [cloud,lintegral_map (Measure.measurable_coe hb) (sample_measurable n)]
  simp only [sample,sum_apply,Measure.dirac_apply' _ hb]
  rw [lintegral_finsetSum (f := fun (i : Fin n) (x : Fin n → E) => B.indicator 1 (x i)) _ (fun i _ => (measurable_one.indicator hb).comp (measurable_pi_apply i))]
  have he (i : Fin n) :
      (∫⁻ x, B.indicator 1 (x i) ∂Measure.pi (fun _ : Fin n => Q)) = Q B :=
    ((measurePreserving_eval (fun _ : Fin n => Q) i).lintegral_comp
      (measurable_one.indicator hb)).trans (lintegral_indicator_one hb)
  simp [he]

theorem cloud_phase (n : ℕ) (hf : Measurable f) :
    (∫ M, phase 1 (∫ y, f y ∂M) ∂cloud Q n) = (∫ y, phase 1 (f y) ∂Q) ^ n := by
  rw [cloud,integral_map (sample_measurable n).aemeasurable
    (integrable_phase (P := cloud Q n) hf).aestronglyMeasurable]
  simp_rw [sample_integral hf,phase_sum]
  simpa using integral_fintype_prod_eq_pow (ι := Fin n) (μ := Q) (fun y => phase 1 (f y))

def mixture (Q : Measure E) (r : ℝ≥0) : Measure (Measure E) :=
  Measure.sum fun n : ℕ => poissonMeasure r {n} • cloud Q n

instance mixture_probability : IsProbabilityMeasure (mixture Q r) := by
  constructor
  simp only [mixture,Measure.sum_apply _ MeasurableSet.univ,smul_apply,
    smul_eq_mul,measure_univ,mul_one,Noise.poisson_mass]

theorem mixture_mean : (mixture Q r).join = r • Q := by
  ext B hB
  rw [Measure.join_apply hB,mixture,lintegral_sum_measure,Measure.coe_nnreal_smul_apply]
  simp_rw [lintegral_smul_measure,cloud_mean Q _ hB]
  rw [← Noise.poisson_mean r,← ENNReal.tsum_mul_right]
  exact tsum_congr fun _ => by ring

theorem generating_function (r : ℝ≥0) (z : ℂ) :
    (∑' n : ℕ, (poissonMeasure r).real {n} • z ^ n) =
      Complex.exp ((r:ℝ) • (z - 1)) := by
  calc
    _ = ∑' n : ℕ, Complex.exp (-(r:ℂ)) * (((r:ℂ)*z)^n / n.factorial) := by
      refine tsum_congr fun n => ?_
      rw [poissonMeasure_real_singleton,Complex.real_smul]
      push_cast
      rw [mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*z)).tsum_eq,
        ← Complex.exp_eq_exp_ℂ,← Complex.exp_add,Complex.real_smul]
      congr 1
      ring

theorem mixture_spec : Spec (r • Q) (mixture Q r) := by
  refine ⟨inferInstance,mixture_mean Q r,?_⟩
  intro f hf _
  have hi : Integrable (fun y => phase 1 (f y)) Q :=
    Integrable.of_bound (((phase_continuous 1).measurable.comp hf).aestronglyMeasurable) 1
      (ae_of_all _ fun _ => (norm_phase _ _).le)
  have h : (∫ x, exponent f x ∂Q) = (∫ x, phase 1 (f x) ∂Q) - 1 := by
    unfold exponent
    rw [integral_sub hi (integrable_const (1 : ℂ))]
    simp
  rw [integral_smul_nnreal_measure,h,NNReal.smul_def,← generating_function,
    mixture,integral_sum_measure (integrable_phase (P := mixture Q r) hf)]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure,cloud_phase Q _ hf]
  rfl

variable [Nonempty E]

def finiteLaw (μ : Measure E) [IsFiniteMeasure μ] : Measure (Measure E) :=
  let M : FiniteMeasure E := ⟨μ,inferInstance⟩
  mixture M.normalize M.mass

theorem finite_spec (μ : Measure E) [IsFiniteMeasure μ] : Spec μ (finiteLaw μ) := by
  let M : FiniteMeasure E := ⟨μ,inferInstance⟩
  have hm : μ = M.mass • (M.normalize : Measure E) :=
    (congrArg (fun v : FiniteMeasure E => (v : Measure E))
      M.self_eq_mass_smul_normalize).trans (FiniteMeasure.toMeasure_smul _ _)
  nth_rw 1 [hm]
  exact mixture_spec _ _

end LevyIntegration.Source.Poisson
