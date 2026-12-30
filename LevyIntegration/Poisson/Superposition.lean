module

public import LevyIntegration.Poisson.Finite
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-! # Countable superposition and the general Poisson law -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

variable (Q : ℕ → Measure (Measure E)) [∀ n, IsProbabilityMeasure (Q n)]

def superpose (Q : ℕ → Measure (Measure E)) [∀ n, IsProbabilityMeasure (Q n)] :=
  (Measure.infinitePi Q).map Measure.sum

theorem measurable_sum : Measurable (Measure.sum : (ℕ → Measure E) → Measure E) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.sum_apply _ hB]
  exact Measurable.tsum fun i => (Measure.measurable_coe hB).comp (measurable_pi_apply i)

instance superpose_probability : IsProbabilityMeasure (superpose Q) := by
  constructor
  rw [superpose,Measure.map_apply measurable_sum MeasurableSet.univ,preimage_univ,measure_univ]

theorem superpose_mean : (superpose Q).join = Measure.sum (fun i => (Q i).join) := by
  ext B hB
  rw [Measure.join_apply hB,superpose,lintegral_map (Measure.measurable_coe hB) measurable_sum]
  simp only [Measure.sum_apply _ hB,Measure.join_apply hB]
  rw [lintegral_tsum (f := fun (i : ℕ) (a : ℕ → Measure E) => a i B) (fun i => ((Measure.measurable_coe hB).comp
    (measurable_pi_apply i)).aemeasurable)]
  exact tsum_congr fun i => (measurePreserving_eval_infinitePi Q i).lintegral_comp
    (Measure.measurable_coe hB)

theorem partial_phase (hf : Measurable f) (s : Finset ℕ) :
    (∫ u, phase 1 (∑ i ∈ s, ∫ y, f y ∂u i) ∂Measure.infinitePi Q) =
      ∏ i ∈ s, ∫ M, phase 1 (∫ y, f y ∂M) ∂Q i := by
  let X (M : Measure E) := phase 1 (∫ y, f y ∂M)
  have hx : Measurable X := (phase_continuous 1).measurable.comp (measurable_sample hf)
  let F := fun v : s → Measure E => ∏ i, X (v i)
  have hF : Measurable F :=
    Finset.measurable_fun_prod _ fun i _ => hx.comp (measurable_pi_apply i)
  have he (u : ℕ → Measure E) : phase 1 (∑ i ∈ s, ∫ y, f y ∂u i) = F (s.restrict u) := by
    rw [← Finset.sum_coe_sort,phase_sum]
    rfl
  simp_rw [he]
  rw [integral_restrict_infinitePi Q hF.aestronglyMeasurable]
  exact (integral_fintype_prod_eq_prod (μ := fun i : s => Q i) (fun _ => X)).trans
    (Finset.prod_coe_sort s (fun i => ∫ M, X M ∂Q i))

theorem superpose_limit (hf : Measurable f)
    (hi : Integrable f (superpose Q).join) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, ∫ M, phase 1 (∫ y, f y ∂M) ∂Q i)
      atTop (𝓝 (∫ M, phase 1 (∫ y, f y ∂M) ∂superpose Q)) := by
  have hs : MeasurePreserving Measure.sum (Measure.infinitePi Q) (superpose Q) :=
    ⟨measurable_sum,rfl⟩
  have hh := hs.quasiMeasurePreserving.ae (sample_integrable rfl hf hi)
  have hh' := (integrable_phase (P := superpose Q) hf).aestronglyMeasurable
  simp_rw [← partial_phase Q hf]
  rw [superpose,integral_map measurable_sum.aemeasurable hh']
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
    (fun _ => ae_of_all _ fun _ => (norm_phase _ _).le) ?_
  · intro n
    exact ((phase_continuous 1).measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_sample hf).comp (measurable_pi_apply i))).aestronglyMeasurable
  · filter_upwards [hh] with u hu
    exact ((phase_continuous 1).tendsto _).comp (hasSum_integral_measure hu).tendsto_sum_nat

theorem superpose_spec {μs : ℕ → Measure E} (h : ∀ i, Spec (μs i) (Q i)) :
    Spec (Measure.sum μs) (superpose Q) := by
  have hm : (superpose Q).join = Measure.sum μs := by
    rw [superpose_mean]
    exact congrArg Measure.sum (funext fun i => (h i).mean)
  refine ⟨inferInstance,hm,?_⟩
  intro f hf hi
  have hl := superpose_limit Q hf (hm.symm ▸ hi)
  have ht := (Complex.continuous_exp.tendsto _).comp
    (hasSum_integral_measure (exponent_integrable hi)).tendsto_sum_nat
  refine tendsto_nhds_unique hl (ht.congr fun n => ?_)
  simp only [Function.comp_apply,Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ =>
    ((h i).functional f hf (hi.mono_measure (Measure.le_sum _ i))).symm

variable [Nonempty E] [SFinite μ]

instance finite_probability (μ : Measure E) [IsFiniteMeasure μ] :
    IsProbabilityMeasure (finiteLaw μ) := (finite_spec μ).probability

/-- A Poisson random measure constructed on the space of all measures. -/
def law (μ : Measure E) [SFinite μ] :=
  superpose (fun n => finiteLaw (sfiniteSeq μ n))

theorem spec (μ : Measure E) [SFinite μ] : Spec μ (law μ) := by
  have h := superpose_spec (fun n => finiteLaw (sfiniteSeq μ n))
    (fun n => finite_spec (sfiniteSeq μ n))
  rw [sum_sfiniteSeq] at h
  exact h

instance probability (μ : Measure E) [SFinite μ] : IsProbabilityMeasure (law μ) :=
  (spec μ).probability

end LevyIntegration.Source.Poisson
