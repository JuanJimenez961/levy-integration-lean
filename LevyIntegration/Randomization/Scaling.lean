module

public import LevyIntegration.Randomization.Realization
public import LevyIntegration.Kernel.Bounds

@[expose] public section

/-! # Scaling a Lévy kernel, including the zero multiplier -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace JumpKernel

variable (J : JumpKernel α)

def scaleMark (p : α × ℝ) (z : ℝ) := p.2 * J.sample p.1 z

private theorem scale_measurable {f : α → ℝ → ℝ} (h : Measurable (uncurry f)) :
    Measurable (fun p : (α × ℝ) × ℝ => p.1.2 * f p.1.1 p.2) :=
  measurable_fst.snd.mul (h.comp (measurable_fst.fst.prodMk measurable_snd))

theorem scaleMark_measurable : Measurable (uncurry J.scaleMark) :=
  scale_measurable J.sample_measurable

theorem scaleMark_at (p : α × ℝ) : Measurable (J.scaleMark p) :=
  measurable_const.mul (J.sample_measurable_at p.1)

def scaled : JumpKernel (α × ℝ) :=
  ofMark reference J.scaleMark_measurable fun p =>
    KernelModel.scaled_mark_finite (J.sample_levy p.1) p.2

theorem scaled_lintegral (x : α) (h : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h0 : f 0 = 0) :
    (∫⁻ z, f z ∂J.scaled.measure (x,h)) = ∫⁻ z, f (h*z) ∂J.measure x := by
  refine (lintegral_image (ν := reference) (J.scaleMark_at (x,h)) hf h0).symm.trans ?_
  exact J.sample_lintegral x (f := fun z => f (h*z)) (hf.comp (measurable_const.mul measurable_id))
    (by simpa using h0)

theorem scaled_integral (x : α) (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (h0 : f 0 = 0) :
    (∫ z, f z ∂J.scaled.measure (x,h)) = ∫ z, f (h*z) ∂J.measure x := by
  refine (integral_image (ν := reference) (J.scaleMark_at (x,h)) hf h0).symm.trans ?_
  exact J.sample_integral x (f := fun z => f (h*z)) (hf.comp (measurable_const.mul measurable_id))
    (by simpa using h0)

theorem scaled_law (x : α) (h : ℝ) :
    J.scaled.measure (x,h) = ((J.measure x).map (fun z => h*z)).restrict {0}ᶜ := by
  refine Measure.ext fun s hs => ?_
  let t := s ∩ {0}ᶜ
  have ht : MeasurableSet t := hs.inter (measurableSet_singleton _).compl
  have h0 : t.indicator (1 : ℝ → ℝ≥0∞) 0 = 0 :=
    indicator_of_notMem (show 0 ∉ t from fun he => he.2 rfl) _
  have he := J.scaled_lintegral x h (measurable_one.indicator ht) h0
  rw [lintegral_indicator_one ht,
    ← lintegral_map (measurable_one.indicator ht) (g := fun z => h*z)
      (measurable_const.mul measurable_id),lintegral_indicator_one ht] at he
  rw [Measure.restrict_apply hs]
  exact (measure_sdiff_null (J.scaled.noZero (x,h))).symm.trans he

@[simp] theorem scaled_zero (x : α) : J.scaled.measure (x,0) = 0 := by
  refine Measure.ext fun s hs => ?_
  rw [scaled_law,Measure.restrict_apply hs,
    Measure.map_apply (f := fun z : ℝ => 0*z) (measurable_const.mul measurable_id) (hs.inter (measurableSet_singleton _).compl)]
  simp

end JumpKernel
end LevyIntegration
