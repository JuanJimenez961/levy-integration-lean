module

public import LevyIntegration.Poisson.Functional
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-! # Independence of vector tests with disjoint supports -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [SecondCountableTopology W] [CompleteSpace W]
    {F : E → V} {G : E → W} {X : Measure E → V} {Y : Measure E → W}

structure Test (μ : Measure E) (P : Measure (Measure E)) (F : E → V) (X : Measure E → V) : Prop where
  measurable : Measurable F
  integrable : Integrable F μ
  observable : Measurable X
  sample : ∀ᵐ M ∂P, Integrable F M ∧ (∫ x, F x ∂M) = X M

omit [BorelSpace V] [SecondCountableTopology V] [BorelSpace W] [SecondCountableTopology W] in
theorem Test.pair (hx : Test μ P F X) (hy : Test μ P G Y) :
    Test μ P (fun x => (F x,G x)) (fun M => (X M,Y M)) := by
  refine ⟨hx.measurable.prodMk hy.measurable,hx.integrable.prodMk hy.integrable,
    hx.observable.prodMk hy.observable,?_⟩
  filter_upwards [hx.sample,hy.sample] with M hf hg
  have hi := hf.1.prodMk hg.1
  refine ⟨hi,Prod.ext ?_ ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ V W).integral_comp_comm hi).symm.trans hf.2
  · exact ((ContinuousLinearMap.snd ℝ V W).integral_comp_comm hi).symm.trans hg.2

omit [SecondCountableTopology V] in
theorem Test.transform (hx : Test μ P F X) (h : Spec μ P) (L : StrongDual ℝ V) :
    charFunDual (P.map X) L = Complex.exp (∫ x, exponent (L ∘ F) x ∂μ) := by
  rw [← h.functional _ (L.continuous.measurable.comp hx.measurable)
    (L.integrable_comp hx.integrable),charFunDual_apply,
    integral_map hx.observable.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [hx.sample] with M hM
  have he : (∫ y, (L ∘ F) y ∂M) = L (X M) := (L.integral_comp_comm hM.1).trans
    (congrArg L hM.2)
  simp only [he,phase,mul_one]

theorem Test.indep (hx : Test μ P F X) (hy : Test μ P G Y) (h : Spec μ P)
    (hd : ∀ x, F x = 0 ∨ G x = 0) : IndepFun X Y P := by
  have := h.probability
  apply (indepFun_iff_charFunDual_prod hx.observable.aemeasurable hy.observable.aemeasurable).mpr
  intro L
  let L₁ := L.comp (ContinuousLinearMap.inl ℝ V W)
  let L₂ := L.comp (ContinuousLinearMap.inr ℝ V W)
  have he : exponent (L ∘ fun x => (F x,G x)) =
      fun x => exponent (L₁ ∘ F) x + exponent (L₂ ∘ G) x := by
    funext x
    rcases hd x with h₀|h₀ <;> simp [exponent,h₀,L₁,L₂,show L (0,0) = 0 from map_zero L]
  rw [(hx.pair hy).transform h,hx.transform h,hy.transform h,he,← Complex.exp_add]
  exact congrArg Complex.exp (integral_add
    (exponent_integrable (L₁.integrable_comp hx.integrable))
    (exponent_integrable (L₂.integrable_comp hy.integrable)))

end LevyIntegration.Source.Poisson
