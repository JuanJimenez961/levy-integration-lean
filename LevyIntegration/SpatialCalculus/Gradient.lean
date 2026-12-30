module

public import LevyIntegration.SpatialCalculus.Covariance
public import LevyIntegration.Kernel.Exponential

@[expose] public section

/-! # Predictability of spatial left limits and first derivatives -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

open Ito
variable {X : ℝ≥0 → Ω → ℝ}
variable {ι : Type*} [Fintype ι] {F : ι → Integrand E Ω} {V : ι → ℝ≥0 → Ω → ℝ}
    {f : (ι → ℝ) → ℝ}

def lag (E : Type*) (X : ℝ≥0 → Ω → ℝ) : Integrand E Ω :=
  fun q => leftEval X q.1.1.toNNReal q.2

theorem lag_predictable (ha : Adapted ξ.F X) :
    Measurable[predictableSpace ξ E] (lag E X) := by
  apply predictableSpace_iff.mpr
  constructor
  · have h : Measurable (fun z : (ℝ × E) × Ω => (z.1.1.toNNReal,z.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst.fst).prodMk measurable_snd
    have hm := (leftEval_measurable (ξ := ξ) (M := X) ha).comp h
    simp only [comp_def,uncurry] at hm
    exact hm
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  simp only [lag,Real.toNNReal_coe]
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × E => z.1) := measurable_fst
  have h := (leftEval_predictable (ξ := ξ) (M := X) ha).comp hm
  simp only [comp_def,uncurry] at h
  exact h

omit m [MeasurableSpace E] in
theorem lag_eq_leftLim {ω : Ω} (hx : IsCadlag (fun t => X t ω)) {s : ℝ} (hs : 0 < s)
    (x : E) : lag E X ((s,x),ω) = leftLim (realPath X ω) s := by
  rw [realPath_left hx hs,← leftEval_eq_leftLim hx (Real.toNNReal_pos.mpr hs)]
  rfl

def gradient (V : ι → ℝ≥0 → Ω → ℝ) (f : (ι → ℝ) → ℝ) (F : ι → Integrand E Ω) :
    Integrand E Ω :=
  fun q => fderiv ℝ f (fun i => lag E (V i) q) (fun i => F i q)

theorem gradient_predictable (hp : ∀ i, Measurable[predictableSpace ξ E] (F i))
    (ha : ∀ i, Adapted ξ.F (V i)) (hf : ContDiff ℝ 1 f) :
    Measurable[predictableSpace ξ E] (gradient V f F) := by
  have hm : Continuous (fun q : (ι → ℝ) × (ι → ℝ) => fderiv ℝ f q.1 q.2) :=
    ((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd
  let : MeasurableSpace ((ℝ × E) × Ω) := predictableSpace ξ E
  have he : Measurable (fun q : (ℝ × E) × Ω => fun i => lag E (V i) q) :=
    Measurable.of_eval fun i => lag_predictable (ha i)
  have hg : Measurable (fun q : (ℝ × E) × Ω => fun i => F i q) :=
    Measurable.of_eval hp
  exact hm.measurable.comp (he.prodMk hg)

namespace Transport

variable (T : Transport d μ)

omit m in
theorem pull_lag_mul (X : ℝ≥0 → Ω → ℝ) (H : Integrand E Ω) :
    T.pull (lag E X * H) = Noise.lag d X * T.pull H := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [Pi.mul_apply,T.pull_inside _ hy,T.pull_inside _ hy]
    rfl
  simp [T.pull_outside _ hy]

omit m [Fintype ι] in
theorem pull_gradient (V : ι → ℝ≥0 → Ω → ℝ) (f : (ι → ℝ) → ℝ) (F : ι → Integrand E Ω) :
    T.pull (gradient V f F) = gradientField V f (fun i => T.pull (F i)) := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · simp only [T.pull_inside _ hy,gradientField]
    rfl
  simp only [T.pull_outside _ hy,gradientField]
  exact (map_zero _).symm

end Transport
end Spatial
end LevyIntegration
