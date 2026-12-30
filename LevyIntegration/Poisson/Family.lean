module

public import LevyIntegration.Poisson.Vector

@[expose] public section

/-! # Joint independence of finitely many Poisson observations -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

variable {ι : Type*} [Fintype ι] {F : ι → E → ℝ} {X : ι → Measure E → ℝ}
    {C : ι → Set E}

theorem Test.vector (hx : ∀ i, Test μ P (F i) (X i)) :
    Test μ P (fun x i => F i x) (fun M i => X i M) := by
  refine ⟨Measurable.of_eval (fun i => (hx i).measurable),
    Integrable.of_eval (fun i => (hx i).integrable),Measurable.of_eval (fun i => (hx i).observable),?_⟩
  filter_upwards [ae_all_iff.mpr fun i => (hx i).sample] with M hM
  refine ⟨Integrable.of_eval (fun i => (hM i).1),?_⟩
  funext i
  exact (eval_integral (f := fun x i => F i x) (fun i => (hM i).1) i).trans (hM i).2

omit m in
theorem split_exponent [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ))
    (hd : Pairwise fun i j => Disjoint (support (F i)) (support (F j))) (x : E) :
    exponent (L ∘ fun y i => F i y) x =
      ∑ i, exponent ((L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) ∘ F i) x := by
  by_cases h : ∀ i, F i x = 0
  · have he : (fun i => F i x) = 0 := funext h
    simp only [exponent,comp_apply,he]
    simp only [h,map_zero,phase_zero,sub_self,Finset.sum_const_zero]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz (j : ι) (hj : j ≠ i) : F j x = 0 := by
    by_contra hn
    exact disjoint_left.mp (hd hj) hn hi
  have he : (fun j => F j x) = Pi.single i (F i x) := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj,hz j hj]
  rw [Finset.sum_eq_single i]
  · simp only [exponent,comp_apply,he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply]
  · intro j _ hj
    simp only [exponent,comp_apply,hz j hj,map_zero,phase_zero,sub_self]
  · simp

theorem Test.indep_family (hx : ∀ i, Test μ P (F i) (X i)) (h : Spec μ P)
    (hd : Pairwise fun i j => Disjoint (support (F i)) (support (F j))) : iIndepFun X P := by
  classical
  have := h.probability
  apply (iIndepFun_iff_charFunDual_pi (fun i => (hx i).observable.aemeasurable)).mpr
  intro L
  rw [(Test.vector hx).transform h]
  let L' (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  have hi (i : ι) : Integrable (exponent (L' i ∘ F i)) μ :=
    exponent_integrable ((L' i).integrable_comp (hx i).integrable)
  simp_rw [split_exponent L hd]
  rw [integral_finsetSum _ (fun i _ => hi i),Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => ((hx i).transform h (L' i)).symm

theorem Spec.count_test (h : Spec μ P) (hb : MeasurableSet B) (hf : μ B ≠ ∞) :
    Test μ P (B.indicator (fun _ => (1:ℝ))) (fun M => M.real B) := by
  refine ⟨measurable_const.indicator hb,(integrable_indicator_iff hb).mpr (integrableOn_const hf),
    (Measure.measurable_coe hb).ennreal_toReal,?_⟩
  filter_upwards [h.finite hb hf] with M hM
  exact ⟨(integrable_indicator_iff hb).mpr (integrableOn_const hM),by
    rw [integral_indicator_const _ hb,smul_eq_mul,mul_one]⟩

theorem Spec.indep_counts (h : Spec μ P) (hm : ∀ i, MeasurableSet (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hf : ∀ i, μ (C i) ≠ ∞) :
    iIndepFun (fun i (M : Measure E) => M.real (C i)) P := by
  apply Test.indep_family (fun i => h.count_test (hm i) (hf i)) h
  intro i j hij
  exact (hd hij).mono support_indicator_subset support_indicator_subset

end LevyIntegration.Source.Poisson
