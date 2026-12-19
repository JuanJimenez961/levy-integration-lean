module

public import LevyIntegration.SimpleFields

@[expose] public section

/-! # Restriction of a simple predictable field to a deterministic set -/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {D : Set (ST d)}

theorem Predictable.cell (hH : ξ.Predictable H) (hD : MeasurableSet D) :
    ξ.Predictable ((Prod.fst ⁻¹' D).indicator H) := by
  refine ⟨hH.measurable.indicator (hD.preimage measurable_fst), ?_⟩
  have hp := hH.predictable
  rw [← BorelSpace.measurable_eq] at hp ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hp.indicator (hD.preimage (ht.prodMk measurable_snd))

theorem SimpleField.cell (hH : ξ.SimpleField H) (hD : MeasurableSet D) :
    ξ.SimpleField ((Prod.fst ⁻¹' D).indicator H) := by
  obtain ⟨hp,hf,S,hS,hfin,hz⟩ := hH
  refine ⟨hp.cell hD, ?_, S, hS, hfin, ?_⟩
  · refine (hf.insert 0).subset ?_
    rintro _ ⟨z,rfl⟩
    by_cases h : z ∈ Prod.fst ⁻¹' D
    · rw [indicator_of_mem h]
      exact mem_insert_of_mem _ (mem_range_self z)
    · rw [indicator_of_notMem h]
      exact mem_insert _ _
  · intro z h
    simp [indicator, hz z h]

end LevyIntegration.Noise
