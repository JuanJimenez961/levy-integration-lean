module

public import LevyIntegration.SimpleFields

@[expose] public section

/-!
# Predictable envelopes in the Daniell construction

At each point a simple predictable minorant attains the value of the
absolute field. The minorant can depend on the point.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Classical

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}

/-- A nonnegative field that is the pointwise supremum of the nonnegative
simple predictable fields below it. -/
def FromBelow (ξ : Noise d P) (K : Field d Ω) : Prop :=
  (∀ z, 0 ≤ K z) ∧ ∀ z, IsLUB {r : ℝ | ∃ F, ξ.SimpleField F ∧
    (∀ w, 0 ≤ F w) ∧ (∀ w, F w ≤ K w) ∧ F z = r} (K z)

/-- An absolute predictable field is an admissible envelope for the
infimum in the definition of the Daniell mean. -/
theorem abs_fromBelow (hH : ξ.Predictable H) : ξ.FromBelow (fun z => |H z|) := by
  refine ⟨fun _ => abs_nonneg _, fun z => IsGreatest.isLUB ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp
      (show z.1 ∈ ⋃ i, spanningSets (base d) i by rw [iUnion_spanningSets]; exact mem_univ _)
    let D := spanningSets (base d) i
    have hD : MeasurableSet D := measurableSet_spanningSets _ i
    let F : Field d Ω := fun w => if w.1 ∈ D ∧ |H z| ≤ |H w| then |H z| else 0
    have hp : ξ.Predictable F := by
      constructor
      · exact Measurable.ite ((hD.preimage measurable_fst).inter
          (measurableSet_le measurable_const (continuous_abs.measurable.comp hH.measurable)))
          measurable_const measurable_const
      · have hh := hH.predictable
        rw [← BorelSpace.measurable_eq] at hh ⊢
        let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
        have ht : Measurable (fun q : (ℝ≥0 × Ω) × Space d => (q.1.1 : ℝ)) :=
          measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
        exact Measurable.ite ((hD.preimage (ht.prodMk measurable_snd)).inter
          (measurableSet_le measurable_const (continuous_abs.measurable.comp hh)))
          measurable_const measurable_const
    refine ⟨F, ⟨hp, ?_, D, hD, (measure_spanningSets_lt_top _ i).ne, ?_⟩, ?_, ?_, ?_⟩
    · refine ((finite_singleton (0:ℝ)).insert |H z|).subset ?_
      rintro _ ⟨w,rfl⟩
      unfold F
      split <;> simp
    · intro w hw
      simp [F, hw]
    · intro w
      unfold F
      split <;> simp
    · intro w
      unfold F
      split
      · exact ‹w.1 ∈ D ∧ |H z| ≤ |H w|›.2
      · exact abs_nonneg _
    · exact ite_eq_left ⟨hi, le_rfl⟩
  · rintro _ ⟨F, _, _, hle, rfl⟩
    exact hle z

end LevyIntegration.Noise
