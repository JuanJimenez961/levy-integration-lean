module

public import LevyIntegration.BasicTheory

@[expose] public section

/-!
# A jump integral on a set of mass at most one

A probability measure that gives every positive set mass at least one
makes every real measurable function constant almost everywhere.
-/

open MeasureTheory Set
open scoped ENNReal
namespace LevyIntegration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X} {f : X → ℝ}

private theorem constant_at_unit_mass [IsProbabilityMeasure μ]
    (hμ : ∀ E : Set X, μ E < 1 → μ E = 0) (hf : Measurable f) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ => c := by
  have cuts : ∀ᵐ x ∂μ, ∀ q : ℚ, f x < (q:ℝ) ↔ μ {y | f y < (q:ℝ)} = 1 := by
    refine ae_all_iff.mpr fun q => ?_
    have hm : MeasurableSet {y | f y < (q:ℝ)} := measurableSet_lt hf measurable_const
    rcases (show μ {y | f y < (q:ℝ)} ≤ 1 from prob_le_one).lt_or_eq with h | h
    · rw [ae_iff]
      simpa only [h.ne, iff_false, not_not] using hμ _ h
    · have hcut : ∀ᵐ x ∂μ, f x < (q:ℝ) := by
        rw [ae_iff]
        change μ ({y | f y < (q:ℝ)}ᶜ) = 0
        rw [measure_compl hm (measure_ne_top _ _), h, measure_univ, tsub_self]
      exact hcut.mono fun _ hx => iff_of_true hx h
  obtain ⟨x,hx⟩ := cuts.exists
  refine ⟨f x, ?_⟩
  filter_upwards [cuts] with y hy
  rcases lt_trichotomy (f y) (f x) with h | h | h
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact (hq'.not_ge ((hx q).mpr ((hy q).mp hq)).le).elim
  · exact h
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact (hq'.not_ge ((hy q).mpr ((hx q).mp hq)).le).elim

/-- On a set containing at most one point, the capped square of the
integral is the integral of the capped square. -/
theorem one_point_sq (hμ : ∀ E : Set X, μ E < 1 → μ E = 0)
    (ha : MeasurableSet A) (hle : μ A ≤ 1) (hf : Measurable f) (hz : ∀ x ∉ A, f x = 0) :
    (∫⁻ x, min 1 (‖f x‖ₑ ^ (2:ℕ)) ∂μ) = min 1 (‖∫ x, f x ∂μ‖ₑ ^ (2:ℕ)) := by
  have hs : Function.support (fun x => min 1 (‖f x‖ₑ ^ (2:ℕ))) ⊆ A := by
    intro x hx
    by_contra h
    exact hx (by simp [hz x h])
  rw [← setLIntegral_eq_of_support_subset hs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rcases hle.lt_or_eq with h | h
  · simp [Measure.restrict_eq_zero.mpr (hμ A h)]
  · let _ : IsProbabilityMeasure (μ.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ, h]⟩
    have ht : ∀ E : Set X, μ.restrict A E < 1 → μ.restrict A E = 0 := by
      intro E
      rw [Measure.restrict_apply' ha]
      exact hμ _
    obtain ⟨c, hc⟩ := constant_at_unit_mass ht hf
    have he : (fun x => min 1 (‖f x‖ₑ ^ (2:ℕ))) =ᵐ[μ.restrict A]
        (fun _ => min 1 (‖c‖ₑ ^ (2:ℕ))) := by
      filter_upwards [hc] with x hx
      simp only [hx]
    rw [lintegral_congr_ae he, integral_congr_ae hc]
    simp [lintegral_const, integral_const, Measure.real]

end LevyIntegration
