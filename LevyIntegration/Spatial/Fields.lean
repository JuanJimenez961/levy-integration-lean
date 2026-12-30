module

public import LevyIntegration.Spatial.Transport
public import LevyIntegration.Randomization.Predictable

@[expose] public section

/-! # Pullback of general predictable fields -/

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

abbrev Integrand (E Ω : Type*) := (ℝ × E) × Ω → ℝ

abbrev predictableSpace (ξ : Noise d P) (E : Type*) [MeasurableSpace E] :
    MeasurableSpace ((ℝ × E) × Ω) :=
  inferInstance ⊓ MeasurableSpace.map
    (fun q : (ℝ≥0 × Ω) × E => (((q.1.1:ℝ),q.2),q.1.2))
    (ξ.F.predictable.prod inferInstance)

variable {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

theorem predictableSpace_iff :
    Measurable[predictableSpace ξ E] p ↔ Measurable p ∧
      Measurable[ξ.F.predictable.prod (inferInstance : MeasurableSpace E)]
        (fun q : (ℝ≥0 × Ω) × E => p (((q.1.1:ℝ),q.2),q.1.2)) :=
  ⟨fun h => ⟨fun _ hs => (h hs).1,fun _ hs => (h hs).2⟩,
    fun h _ hs => ⟨h.1 hs,h.2 hs⟩⟩

def beforeTime (t : ℝ≥0) (H : Integrand E Ω) : Integrand E Ω :=
  {q : (ℝ × E) × Ω | 0 < q.1.1 ∧ q.1.1 ≤ (t:ℝ)}.indicator H

def stopped (τ : Ω → WithTop ℝ≥0) (H : Integrand E Ω) : Integrand E Ω :=
  {q : (ℝ × E) × Ω | 0 < q.1.1 ∧ (q.1.1.toNNReal : WithTop ℝ≥0) ≤ τ q.2}.indicator H

theorem point_predictable (ξ : Noise d P) :
    Measurable[predictableSpace ξ E] (Prod.fst : (ℝ × E) × Ω → ℝ × E) := by
  refine predictableSpace_iff.mpr ⟨measurable_fst,?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  exact (measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)).prodMk
    measurable_snd

theorem beforeTime_predictable (h : Measurable[predictableSpace ξ E] H) (t : ℝ≥0) :
    Measurable[predictableSpace ξ E] (beforeTime t H) := by
  have ht := (point_predictable (E := E) ξ).fst
  exact h.indicator ((measurableSet_lt measurable_const ht).inter
    (measurableSet_le ht measurable_const))

theorem stopped_predictable (h : Measurable[predictableSpace ξ E] H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ξ.F τ) :
    Measurable[predictableSpace ξ E] (stopped τ H) := by
  apply h.indicator
  constructor
  · have hm : Measurable (fun q : (ℝ × E) × Ω => (q.1.1.toNNReal : WithTop ℝ≥0)) := by
      fun_prop
    exact (measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le hm (hτ.measurable'.comp measurable_snd))
  have ht : MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω |
      0 < (z.1:ℝ) ∧ ((z.1:ℝ).toNNReal : WithTop ℝ≥0) ≤ τ z.2} := by
    simp only [Real.toNNReal_coe]
    exact (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp
      ξ.predictable_time)).inter (predictable_stochastic_interval hτ)
  exact ht.preimage measurable_fst

namespace Transport

variable (T : Transport d μ)

def parameter (p : (ℝ × E) × Ω → α) (q : ST d × Ω) := p (T.point q.1,q.2)

theorem parameter_predictable (hp : Measurable[predictableSpace ξ E] p) :
    Measurable[ξ.predictableSpace] (T.parameter p) := by
  obtain ⟨hm,ht⟩ := predictableSpace_iff.mp hp
  refine Noise.predictableSpace_iff.mpr
    ⟨hm.comp ((T.point_measurable.comp measurable_fst).prodMk measurable_snd),?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  rw [← BorelSpace.measurable_eq]
  have h : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1:ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact ht.comp (measurable_fst.prodMk (T.loc_measurable.comp (h.prodMk measurable_snd)))

/-- Extend by zero outside the domain of the transport. -/
def pull (H : Integrand E Ω) : Field d Ω :=
  (Prod.fst ⁻¹' T.domain).indicator (T.parameter H)

theorem pull_predictable (hH : Measurable[predictableSpace ξ E] H) :
    ξ.Predictable (T.pull H) :=
  (ξ.predictableRegion_of_measurable T.measurable).indicator
    (predictable_iff_measurable.mpr (T.parameter_predictable hH))

omit m in
theorem pull_apply (H : Integrand E Ω) (y : ST d) (ω : Ω) :
    T.pull H (y,ω) = T.domain.indicator (fun z => H (T.point z,ω)) y := by
  by_cases hy : y ∈ T.domain <;> simp [pull,parameter,hy]

omit m in
theorem pull_beforeTime (H : Integrand E Ω) (t : ℝ≥0) :
    T.pull (beforeTime t H) = upTo t (T.pull H) := by
  funext q
  by_cases hy : q.1 ∈ T.domain <;> simp [pull,parameter,beforeTime,upTo,point,hy,indicator]
  grind

omit m in
theorem pull_stopped (H : Integrand E Ω) (τ : Ω → WithTop ℝ≥0) :
    T.pull (stopped τ H) = stopAt τ (T.pull H) := by
  funext q
  by_cases hy : q.1 ∈ T.domain <;> simp [pull,parameter,stopped,stopAt,point,hy,indicator]
  all_goals grind

end Transport
end Spatial
end LevyIntegration
