module

public import LevyIntegration.KernelFubini.Envelope
public import LevyIntegration.SpatialDaniell.Laws

@[expose] public section

/-! # Stochastic Fubini on the target spatial space -/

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

variable {β : Type*} [mb : MeasurableSpace β] {ρ : Measure β} {w : β → ℝ}
    {V : β → Integrand E Ω}

structure JointPredictable (ξ : Noise d P) (V : β → Integrand E Ω) : Prop where
  measurable : Measurable (uncurry V)
  predictable : Measurable[mb.prod (ξ.F.predictable.prod inferInstance)]
    (fun q : β × (ℝ≥0 × Ω) × E => V q.1 (((q.2.1.1:ℝ),q.2.2),q.2.1.2))

theorem JointPredictable.section_predictable (hp : JointPredictable ξ V) (a : β) :
    Measurable[predictableSpace ξ E] (V a) :=
  predictableSpace_iff.mpr
    ⟨hp.measurable.comp measurable_prodMk_left,hp.predictable.comp measurable_prodMk_left⟩

theorem JointPredictable.integral [SFinite ρ] (hp : JointPredictable ξ V) :
    Measurable[predictableSpace ξ E] (fun q => ∫ a, V a q ∂ρ) := by
  apply predictableSpace_iff.mpr
  refine ⟨hp.measurable.stronglyMeasurable.integral_prod_left'.measurable,?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  exact hp.predictable.stronglyMeasurable.integral_prod_left'.measurable

namespace Transport

variable (T : Transport d μ) {B : ξ.KernelModel} {C : LocalTriplet α}

theorem pull_joint (hp : JointPredictable ξ V) :
    ξ.JointPredictable (fun a => T.pull (V a)) := by
  have h : ξ.JointPredictable (fun a => T.parameter (V a)) := by
    refine ⟨hp.measurable.comp (measurable_fst.prodMk
      ((T.point_measurable.comp measurable_snd.fst).prodMk measurable_snd.snd)),?_⟩
    let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    rw [← BorelSpace.measurable_eq (α := Space d)]
    have ht : Measurable (fun z : β × (ℝ≥0 × Ω) × Space d => (z.2.1.1:ℝ)) :=
      measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_snd.fst)
    exact hp.predictable.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk (T.loc_measurable.comp (ht.prodMk measurable_snd.snd))))
  exact h.restrict (ξ.predictableRegion_of_measurable T.measurable)

omit m in
theorem pull_integral (V : β → Integrand E Ω) (ρ : Measure β) :
    T.pull (fun q => ∫ a, V a q ∂ρ) = (fun z => ∫ a, T.pull (V a) z ∂ρ) := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · simp only [T.pull_inside _ hy]
  simp [T.pull_outside _ hy]

variable {T} [SFinite ρ]

theorem Represents.fubini_of_envelope (h : T.Represents B C p)
    (hp : JointPredictable ξ V) (hw : Integrable w ρ)
    (hh : Measurable[predictableSpace ξ E] H)
    (ha : ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂μ) ≠ ∞)
    (hb : ∀ a q, |V a q| ≤ |w a| * |H q|) :
    ∃ I : β → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, B.IsIntegral (T.pull (V a)) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      B.IsIntegral (T.pull (fun q => ∫ a, V a q ∂ρ)) (fun ω => ∫ a, I a ω ∂ρ) := by
  rw [T.pull_integral]
  refine KernelModel.fubini_of_envelope (T.pull_joint hp) hw (T.pull_predictable hh)
    ((h.admissible (predictableSpace_iff.mp hh).1).mpr ha) ?_
  rintro a ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [T.pull_inside _ hy,T.pull_inside _ hy]
    exact hb a _
  simp [T.pull_outside _ hy]

theorem Represents.daniell_fubini [SigmaFinite μ] (h : T.Represents B C p)
    (hp : JointPredictable ξ V) (hw : Integrable w ρ)
    (hh : Measurable[predictableSpace ξ E] H) (ha : T.DaniellIntegrable B H)
    (hb : ∀ a q, |V a q| ≤ |w a| * |H q|) :
    ∃ I : β → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, T.Extension B (V a) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      T.Extension B (fun q => ∫ a, V a q ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  obtain ⟨I,hI,hi,hi',h'⟩ := h.fubini_of_envelope hp hw hh ((intrinsic_criterion h hh).mp ha) hb
  exact ⟨I,hI,fun a => (spatial_extension_iff h (hp.section_predictable a)).mpr (hi a),
    hi',(spatial_extension_iff h hp.integral).mpr h'⟩

open LocalTriplet

theorem fubini_of_envelope (T : Transport d μ) {D : LocalTriplet (ℝ × E)}
    {F : β → Integrand E (driver.Samples d)} {K : Integrand E (driver.Samples d)}
    (hp : JointPredictable (noise d) F) (hw : Integrable w ρ)
    (hh : Measurable[predictableSpace (noise d) E] K) (ha : Admissible μ D K)
    (hb : ∀ a q, |F a q| ≤ |w a| * |K q|) :
    ∃ I : β → driver.Samples d → ℝ, Measurable (uncurry I) ∧
      (∀ a, T.IsIntegral D (F a) (I a)) ∧
      (∀ᵐ ω ∂driver.probabilityMeasure d, Integrable (fun a => I a ω) ρ) ∧
      T.IsIntegral D (fun q => ∫ a, F a q ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  obtain ⟨I,hI,hi,hi',he⟩ := (T.represents_model D).fubini_of_envelope hp hw hh ha hb
  exact ⟨I,hI,fun a => ⟨hp.section_predictable a,hi a⟩,hi',hp.integral,he⟩

end Transport
end Spatial
end LevyIntegration
