module

public import LevyIntegration.CanonicalBase

@[expose] public section

/-!
# Tails of the space-time cutoffs

At a fixed localization level, square integrability controls the marks
between two cutoffs. The discarded probability tends to zero as the
localization level tends to infinity.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}

/-- Absolute finiteness of the characteristic suffices to remove the level cutoff. -/
theorem level_compl_tendsto (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    Tendsto (fun m => P (ξ.levelEvent H m)ᶜ) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  have hmono : Antitone (fun n => (ξ.levelEvent H n)ᶜ) := by
    intro i j hij ω hω hi
    exact hω (lt_of_lt_of_le (show ξ.mass H ω < (i:ℝ≥0∞) from hi) (Nat.cast_le.mpr hij))
  have hz : P (⋂ m, (ξ.levelEvent H m)ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (levelEvent_cover ha))
    rintro ω hω ⟨m,hm⟩
    exact mem_iInter.mp hω m hm
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (levelEvent_meas hH n).compl.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  rwa [hz] at ht

end LevyIntegration.Noise
