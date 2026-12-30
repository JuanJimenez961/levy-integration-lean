module

public import LevyIntegration.Fubini.Sections
public import LevyIntegration.Gaussian.Construction.Graph

@[expose] public section

/-! # Interchanging parameter integration with a Hilbert space operator -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Fubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {μ : Measure β} {h : α → Lp ℝ 2 μ} {H : α → β → ℝ}

open Noise.GaussianConstruction

/-- A norm-preserving operator on a possibly nonclosed domain extends
continuously. Projection onto the closed domain is used only for the
proof, never to define an integral outside its predictable domain. -/
theorem operator {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {S : Set (E × F)} (hs : Matches S) :
    ∃ V : E →L[ℝ] F, ∀ z ∈ S, V z.1 = z.2 := by
  have := hs.closed.completeSpace_coe
  obtain ⟨L,hL⟩ := hs.extend (domain S) le_rfl
  refine ⟨L.toContinuousLinearMap.comp (domain S).orthogonalProjectionOnto,?_⟩
  rintro ⟨x,y⟩ h
  have hx : x ∈ domain S := ⟨(x,y),graph_mem h,rfl⟩
  let u : domain S := ⟨x,hx⟩
  change L ((domain S).orthogonalProjectionOnto u.val) = y
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact hs.unique (hL u) (graph_mem h)

variable {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    [SigmaFinite μ] [SigmaFinite ν] [SFinite ρ]

/-- Apply a bounded linear map to a parameterized family of real L² classes.
The resulting jointly measurable version represents the given map for
every parameter. -/
theorem exchange (V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) (hH : Measurable (uncurry H))
    (hm : ∀ a, MemLp (H a) 2 μ)
    (hi : Integrable (fun a => (eLpNorm (H a) 2 μ).toReal) ρ) :
    ∃ I : α → γ → ℝ, Measurable (uncurry I) ∧
      (∀ a, I a =ᵐ[ν] V ((hm a).toLp (H a))) ∧
      (∀ᵐ c ∂ν, Integrable (fun a => I a c) ρ) ∧
      (∀ᵐ b ∂μ, Integrable (fun a => H a b) ρ) ∧
      ∃ f : Lp ℝ 2 μ, (fun b => ∫ a, H a b ∂ρ) =ᵐ[μ] f ∧
        (fun c => ∫ a, I a c ∂ρ) =ᵐ[ν] V f := by
  let f (a : α) := (hm a).toLp (H a)
  have hf : Integrable f ρ := integrable_sections hH hm hi
  obtain ⟨I,hI,he⟩ := joint (V.continuous.comp_stronglyMeasurable (sections hH hm))
  have hr := integral_ae hf hH (ae_of_all _ fun a => (hm a).coeFn_toLp.symm)
  have hs := integral_ae (V.integrable_comp hf) hI (ae_of_all _ he)
  exact ⟨I,hI,he,hs.1,hr.1,∫ a, f a ∂ρ,hr.2,by
    rw [← V.integral_comp_comm hf]
    exact hs.2⟩

end LevyIntegration.Fubini
