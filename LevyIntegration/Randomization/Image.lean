module

public import LevyIntegration.Randomization.Layers

@[expose] public section

/-! # Kernels defined by measurable mark transformations -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace JumpKernel

variable {ν : Measure ℝ} {g : ℝ → ℝ}

theorem lintegral_image (hg : Measurable g) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (h0 : f 0 = 0) :
    (∫⁻ z, f (g z) ∂ν) = ∫⁻ z, f z ∂(ν.map g).restrict {0}ᶜ := by
  rw [← lintegral_map hf hg,← lintegral_indicator (measurableSet_singleton _).compl]
  have he : ({0} : Set ℝ)ᶜ.indicator f = f := by
    apply indicator_eq_self.mpr
    rintro z hz (h : z = 0)
    exact hz (h ▸ h0)
  rw [he]

theorem integral_image (hg : Measurable g) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (h0 : f 0 = 0) :
    (∫ z, f (g z) ∂ν) = ∫ z, f z ∂(ν.map g).restrict {0}ᶜ := by
  rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  simpa using h0

variable (ν : Measure ℝ) [SFinite ν] {F : α → ℝ → ℝ}

def imageMeasure (hf : Measurable (uncurry F)) : Kernel α ℝ where
  toFun x := (ν.map (F x)).restrict {0}ᶜ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm (x : α) : Measurable (F x) := hf.comp (measurable_prodMk_left (x := x))
    have ht := hs.inter (measurableSet_singleton (0:ℝ)).compl
    have h : Measurable (fun p : α × ℝ => (s ∩ {0}ᶜ).indicator (1 : ℝ → ℝ≥0∞) (F p.1 p.2)) :=
      (measurable_one.indicator ht).comp hf
    convert h.lintegral_prod_right' (ν := ν) using 1
    funext x
    rw [Measure.restrict_apply hs,← lintegral_map (measurable_one.indicator ht) (hm x),
      lintegral_indicator_one ht]

def ofMark (hf : Measurable (uncurry F)) (h : ∀ x, (∫⁻ z, cutSquare (F x z) ∂ν) ≠ ∞) :
    JumpKernel α where
  measure := imageMeasure ν hf
  noZero x := by
    change (ν.map (F x)).restrict {0}ᶜ {0} = 0
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    simp
  levy x := by
    have hm : Measurable (F x) := hf.comp (measurable_prodMk_left (x := x))
    exact (lintegral_image hm cutSquare_meas cutSquare_zero).symm.trans_ne (h x)

end JumpKernel
end LevyIntegration
