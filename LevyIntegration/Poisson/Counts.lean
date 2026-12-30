module

public import LevyIntegration.Poisson.Family

@[expose] public section

/-! # From the characteristic functional to exact Poisson counts -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

variable {ι : Type*} [Fintype ι] {F : ι → E → ℝ} {X : ι → Measure E → ℝ}
    {C : ι → Set E}

theorem Spec.real_law (h : Spec μ P) (hb : MeasurableSet B) (hf : μ B ≠ ∞) :
    P.map (fun M => M.real B) =
      (poissonMeasure (μ B).toNNReal).map (fun n : ℕ => (n:ℝ)) := by
  have := h.probability
  apply Measure.ext_of_charFun
  funext t
  have he : exponent (B.indicator (fun _ => t)) = B.indicator (fun _ => phase 1 t - 1) := by
    funext x
    by_cases hx : x ∈ B <;> simp [exponent,hx]
  have hl := h.functional (B.indicator (fun _ => t)) (measurable_const.indicator hb)
    ((integrable_indicator_iff hb).mpr (integrableOn_const hf))
  rw [he,integral_indicator_const _ hb] at hl
  rw [charFun_apply,integral_map (h.count_test hb hf).observable.aemeasurable (by fun_prop),
    charFun_map_cast_poissonMeasure]
  simp_rw [integral_indicator_const _ hb,smul_eq_mul] at hl
  simpa only [Real.inner_apply,phase,mul_one,Complex.real_smul,measureReal_def,
    ENNReal.coe_toNNReal_eq_toReal] using hl

theorem Spec.real_atom (h : Spec μ P) (hb : MeasurableSet B) (hf : μ B ≠ ∞) (k : ℕ) :
    P {M | M.real B = k} = poissonMeasure (μ B).toNNReal {k} := by
  have he := congrArg (fun Q : Measure ℝ => Q {(k:ℝ)}) (h.real_law hb hf)
  simp only [Measure.map_apply (h.count_test hb hf).observable (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at he
  have hpre : (fun n : ℕ => (n:ℝ)) ⁻¹' {(k:ℝ)} = {k} := by ext; simp
  rw [hpre] at he
  exact he

theorem Spec.match_counts (h : Spec μ P) (hm : ∀ i, MeasurableSet (C i))
    (hf : ∀ i, μ (C i) ≠ ∞) (k : ι → ℕ) :
    {M : Measure E | ∀ i, M (C i) = (k i:ℝ≥0∞)} =ᵐ[P]
      {M : Measure E | ∀ i, M.real (C i) = (k i:ℝ)} := by
  filter_upwards [ae_all_iff.mpr (fun i => h.finite (hm i) (hf i))] with M hM
  exact (forall_congr' fun i => by
    constructor
    · intro he
      simp [measureReal_def,he]
    · intro he
      rw [measureReal_def] at he
      rw [← ENNReal.ofReal_toReal (hM i),he,ENNReal.ofReal_natCast])

theorem Spec.counts (h : Spec μ P) (hm : ∀ i, MeasurableSet (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hf : ∀ i, μ (C i) ≠ ∞) (k : ι → ℕ) :
    P {M | ∀ i, M (C i) = (k i:ℝ≥0∞)} = ∏ i, poissonMeasure (μ (C i)).toNNReal {k i} := by
  rw [measure_congr (h.match_counts hm hf k)]
  have hi := (h.indep_counts hm hd hf).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => {(k i:ℝ)}) (fun _ _ => measurableSet_singleton _)
  simp only [Finset.mem_univ,iInter_true] at hi
  rw [ofPred_forall]
  refine hi.trans ?_
  exact Finset.prod_congr rfl fun i _ => h.real_atom (hm i) (hf i) (k i)

end LevyIntegration.Source.Poisson
