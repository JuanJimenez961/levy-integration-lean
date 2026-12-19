module

public import LevyIntegration.TimeWindow

@[expose] public section

/-!
# Stopping a cumulative integral

A countable union of initial intervals suffices. No integrability in
expectation is assumed for the unstopped field.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def past (A : ST d × Ω → ℝ≥0∞) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, A (y,ω) ∂window d r

theorem measurable_past {A : ST d × Ω → ℝ≥0∞} (hA : Measurable A) (r : ℝ) :
    Measurable (past A r) := hA.lintegral_prod_left'

/-- A time t belongs to the initial interval if some rational r > t
still has accumulated mass strictly below n. -/
def beforeLevel (A : ST d × Ω → ℝ≥0∞) (n : ℕ) : Set (ST d × Ω) :=
  {z | ∃ r : ℚ, z.1.1 < r ∧ past A r z.2 < n}

theorem measurable_beforeLevel {A : ST d × Ω → ℝ≥0∞} (hA : Measurable A) (n : ℕ) :
    MeasurableSet (beforeLevel A n) := by
  unfold beforeLevel
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun r =>
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const).inter
      (measurableSet_lt ((measurable_past hA r).comp measurable_snd) measurable_const)

omit [MeasurableSpace Ω] in
/-- Pathwise control of the characteristic on the stopped interval. -/
theorem stopped_mass (A : ST d × Ω → ℝ≥0∞) (n : ℕ) (S : ℝ) (ω : Ω) :
    (∫⁻ y in {y | (y,ω) ∈ beforeLevel A n}, A (y,ω) ∂window d S) ≤ n := by
  let I := {r : ℚ // past A r ω < n}
  let E : I → Set (ST d) := fun r => {y | y.1 < (r.val : ℝ)}
  have he : {y | (y,ω) ∈ beforeLevel A n} = ⋃ i, E i := by
    ext y
    simp only [beforeLevel, mem_ofPred_eq, mem_iUnion, E]
    exact ⟨fun ⟨r,hr,hm⟩ => ⟨⟨r,hm⟩, hr⟩, fun ⟨r,hr⟩ => ⟨r.val, hr, r.property⟩⟩
  have hd : Directed (· ⊆ ·) E := by
    intro i j
    rcases le_total (i.val : ℝ) (j.val : ℝ) with h|h
    · exact ⟨j, fun _ hy => lt_of_lt_of_le hy h, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, fun _ hy => lt_of_lt_of_le hy h⟩
  rw [he, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun i => le_trans ?_ i.property.le
  exact lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl

end LevyIntegration

namespace LevyIntegration

/-- A finite pathwise total mass implies eventual inclusion at every time. -/
theorem cover_beforeLevel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ST d × Ω → ℝ≥0∞} (h : ∀ᵐ ω ∂P, (∫⁻ y, A (y,ω) ∂base d) ≠ ∞) (S : ℝ) :
    ∀ᵐ z ∂(window d S).prod P, ∀ᶠ n : ℕ in atTop, z ∈ beforeLevel A n := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hz
  obtain ⟨r, hr⟩ := exists_rat_gt z.1.1
  filter_upwards [eventually_ge_atTop m] with n hn
  refine ⟨r, hr, lt_of_le_of_lt ?_ (lt_of_lt_of_le hm (Nat.cast_le.mpr hn))⟩
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end LevyIntegration
