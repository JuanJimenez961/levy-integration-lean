module

public import LevyIntegration.Randomization.Layers

@[expose] public section

/-! # Realization on a universal reference measure, up to discarded zero marks -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace JumpKernel

variable (J : JumpKernel α)

def draw (n : ℕ) := (J.unitBlock n).exists_measurable_map_eq_unitInterval.choose

theorem draw_measurable (n : ℕ) : Measurable (uncurry (J.draw n)) :=
  (J.unitBlock n).exists_measurable_map_eq_unitInterval.choose_spec.1

theorem draw_map (n : ℕ) (x : α) : volume.map (J.draw n x) = J.unitBlock n x :=
  (J.unitBlock n).exists_measurable_map_eq_unitInterval.choose_spec.2 x

/-- The same reference works simultaneously for all parameters. A zero
output represents a discarded point of the driving Poisson measure. -/
def sample (x : α) (z : ℝ) : ℝ :=
  J.draw (encode_embedding.invFun z).1 x (encode_embedding.invFun z).2

private theorem combine_measurable {F : ℕ → α → unitInterval → ℝ}
    (hf : ∀ n, Measurable (uncurry (F n))) {v : ℝ → ℕ × unitInterval}
    (hv : Measurable v) :
    Measurable (uncurry (fun x z => F (v z).1 x (v z).2)) := by
  let g := fun p : ℕ × (α × unitInterval) => F p.1 p.2.1 p.2.2
  have hm : Measurable g := measurable_from_prod_countable_right hf
  have hd : Measurable (fun p : α × ℝ => v p.2) := hv.comp measurable_snd
  exact hm.comp (hd.fst.prodMk (measurable_fst.prodMk hd.snd))

theorem sample_measurable : Measurable (uncurry J.sample) :=
  combine_measurable J.draw_measurable encode_embedding.measurable_invFun

private theorem curry_measurable {f : α → ℝ → ℝ} (h : Measurable (uncurry f)) (x : α) :
    Measurable (f x) :=
  h.comp (measurable_prodMk_left (x := x))

theorem sample_measurable_at (x : α) : Measurable (J.sample x) :=
  curry_measurable J.sample_measurable x

theorem sample_encode (x : α) (n : ℕ) (u : unitInterval) :
    J.sample x (encode (n,u)) = J.draw n x u := by
  rw [sample,encode_embedding.leftInverse_invFun]

theorem sample_apply (x : α) (hs : MeasurableSet s) (hz : 0 ∉ s) :
    reference (J.sample x ⁻¹' s) = J.measure x s := by
  rw [reference_apply (J.sample_measurable_at x hs),← J.sum_blocks x hs hz]
  refine tsum_congr fun n => ?_
  have hm : Measurable (J.draw n x) := (J.draw_measurable n).comp (measurable_prodMk_left (x := x))
  rw [← J.draw_map n x,Measure.map_apply hm hs]
  refine congrArg volume (Set.ext fun u => ?_)
  change J.sample x (encode (n,u)) ∈ s ↔ J.draw n x u ∈ s
  rw [sample_encode]

theorem sample_law (x : α) :
    (reference.map (J.sample x)).restrict {0}ᶜ = J.measure x := by
  refine Measure.ext fun s hs => ?_
  have ht := hs.inter (measurableSet_singleton (0:ℝ)).compl
  rw [Measure.restrict_apply hs,Measure.map_apply (J.sample_measurable_at x) ht,
    J.sample_apply x ht (fun h => h.2 rfl)]
  exact measure_sdiff_null (J.noZero x)

theorem sample_lintegral (x : α) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h0 : f 0 = 0) :
    (∫⁻ z, f (J.sample x z) ∂reference) = ∫⁻ z, f z ∂J.measure x := by
  rw [← lintegral_map hf (J.sample_measurable_at x),← J.sample_law x,
    ← lintegral_indicator (measurableSet_singleton _).compl]
  have he : ({0} : Set ℝ)ᶜ.indicator f = f := by
    apply indicator_eq_self.mpr
    rintro z hz (h : z = 0)
    exact hz (h ▸ h0)
  rw [he]

theorem sample_integral (x : α) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (h0 : f 0 = 0) :
    (∫ z, f (J.sample x z) ∂reference) = ∫ z, f z ∂J.measure x := by
  rw [← integral_map (J.sample_measurable_at x).aemeasurable hf.aestronglyMeasurable,
    ← J.sample_law x,setIntegral_eq_integral_of_forall_compl_eq_zero]
  simpa using h0

theorem sample_levy (x : α) :
    (∫⁻ z, cutSquare (J.sample x z) ∂reference) ≠ ∞ := by
  rw [J.sample_lintegral x cutSquare_meas cutSquare_zero]
  exact J.levy x

end JumpKernel
end LevyIntegration
