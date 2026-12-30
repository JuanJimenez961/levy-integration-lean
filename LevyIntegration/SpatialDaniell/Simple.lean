module

public import LevyIntegration.Spatial.Basis

@[expose] public section

/-! # Daniell tests on the target space -/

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

/-- Simple fields on the target space use its own measurable sets and
volume. No coordinates on the underlying Euclidean space enter the test. -/
def Simple (μ : Measure (ℝ × E)) (ξ : Noise d P) (H : Integrand E Ω) : Prop :=
  Measurable[predictableSpace ξ E] H ∧ (range H).Finite ∧
    ∃ D : Set (ℝ × E), MeasurableSet D ∧ μ D ≠ ∞ ∧ ∀ q, q.1 ∉ D → H q = 0

theorem Simple.sub (hh : Simple μ ξ H) (hg : Simple μ ξ G) : Simple μ ξ (H - G) := by
  obtain ⟨hm,hr,D,hd,hf,hz⟩ := hh
  obtain ⟨gm,gr,A,ha,he,hw⟩ := hg
  refine ⟨hm.sub gm,?_,D ∪ A,hd.union ha,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,he⟩) (measure_union_le D A),?_⟩
  · refine (Set.Finite.image2 (· - ·) hr gr).subset ?_
    rintro _ ⟨z,rfl⟩
    exact ⟨_,mem_range_self z,_,mem_range_self z,rfl⟩
  intro q h
  simp [hz q (fun hx => h (Or.inl hx)),hw q (fun hx => h (Or.inr hx))]

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

theorem measure_preimage (T : Transport d μ) {D : Set (ℝ × E)} (hd : MeasurableSet D) :
    base d (T.domain ∩ T.point ⁻¹' D) = μ D := by
  have h := T.preserving.measure_preimage hd.nullMeasurableSet
  rw [Measure.restrict_apply' T.measurable,inter_comm] at h
  exact h

theorem pull_simple (T : Transport d μ) (hh : Simple μ ξ H) : ξ.SimpleField (T.pull H) := by
  obtain ⟨hm,hr,D,hd,hf,hz⟩ := hh
  refine ⟨T.pull_predictable hm,?_,T.domain ∩ T.point ⁻¹' D,
    T.measurable.inter (T.point_measurable hd),(T.measure_preimage hd).trans_ne hf,?_⟩
  · refine (hr.insert 0).subset ?_
    rintro _ ⟨⟨y,ω⟩,rfl⟩
    by_cases h : y ∈ T.domain
    · rw [T.pull_inside H h]
      exact mem_insert_of_mem _ (mem_range_self _)
    rw [T.pull_outside H h]
    exact mem_insert _ _
  rintro ⟨y,ω⟩ hy
  by_cases h : y ∈ T.domain
  · rw [T.pull_inside H h]
    exact hz _ (fun ht => hy ⟨h,ht⟩)
  exact T.pull_outside H h ω

/-- The model has the stated local characteristics on the active domain. -/
structure Represents (T : Transport d μ) (B : ξ.KernelModel) (C : LocalTriplet α)
    (p : (ℝ × E) × Ω → α) : Prop where
  predictable : Measurable[predictableSpace ξ E] p
  rate : ∀ y ∈ T.domain, ∀ ω h, B.rate (y,ω) h = C.rate (p (T.point y,ω)) h
  diffusion : ∀ y ∈ T.domain, ∀ ω, B.σ (y,ω) = C.σ (p (T.point y,ω))
  marks : ∀ y ∈ T.domain, ∀ ω (f : ℝ → ℝ≥0∞), Measurable f → f 0 = 0 →
    (∫⁻ z, f (B.K ω (y,z)) ∂ξ.ν) = ∫⁻ z, f z ∂C.jumps.measure (p (T.point y,ω))
  drift : ∀ y ∈ T.domain, ∀ ω h, B.driftAt (y,ω) h = C.corrected (p (T.point y,ω)) h

theorem represents_random (T : Transport d μ) (C : LocalTriplet α)
    (W : ξ.GaussianWhite) (hν : ξ.ν = reference) (hp : Measurable[predictableSpace ξ E] p) :
    T.Represents (T.randomModel C W hν hp) C p := by
  refine ⟨hp,fun y _ ω => C.predictable_rate W hν (T.parameter_predictable hp) (y,ω),
    fun _ _ _ => rfl,?_,fun y _ ω => C.predictable_corrected W hν
      (T.parameter_predictable hp) (y,ω)⟩
  intro y _ ω f hf h0
  rw [hν]
  exact C.jumps.sample_lintegral (p (T.point y,ω)) hf h0

theorem represents_model (T : Transport d μ) (C : LocalTriplet (ℝ × E)) :
    T.Represents (T.model C) C Prod.fst :=
  ⟨point_predictable _,fun y _ ω => (T.triplet C).model_rate y ω,
    fun _ _ _ => rfl,
    fun y _ _ _ hf h0 => (T.triplet C).jumps.sample_lintegral y hf h0,
    fun y _ _ => (T.triplet C).kernel_corrected y⟩

end Transport
end Spatial
end LevyIntegration
