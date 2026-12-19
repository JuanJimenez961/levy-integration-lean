module

public import LevyIntegration.Process.Interval

@[expose] public section

/-!
# Finite-valued approximation of stopping times

Take the first n points of a dense sequence of times, adjoining infinity.
The smallest point in this grid above τ gives a stopping time, and the
corresponding sequence decreases to τ. Truncation at a fixed t makes
the approximants finite in value even on the event {τ = ∞}.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {τ : Ω → WithTop ℝ≥0}

/-- Time at which Mathlib evaluates the stopped process at t. -/
def capTime (t : ℝ≥0) (r : WithTop ℝ≥0) := (min (t : WithTop ℝ≥0) r).untopA

theorem capTime_coe (t : ℝ≥0) (r : WithTop ℝ≥0) :
    (capTime t r : WithTop ℝ≥0) = min ↑t r := by
  have hn : min (↑t : WithTop ℝ≥0) r ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top t))
  rw [capTime, WithTop.untopA_eq_untop hn, WithTop.coe_untop]

theorem capTime_le (t : ℝ≥0) (r : WithTop ℝ≥0) : capTime t r ≤ t :=
  WithTop.coe_le_coe.mp (by rw [capTime_coe]; exact min_le_left _ _)

theorem capTime_mono (t : ℝ≥0) {r s : WithTop ℝ≥0} (hrs : r ≤ s) :
    capTime t r ≤ capTime t s :=
  WithTop.coe_le_coe.mp (by rw [capTime_coe,capTime_coe]; exact min_le_min le_rfl hrs)

theorem capTime_eq_measurable (hτ : IsStoppingTime ξ.F τ) (t i : ℝ≥0) :
    MeasurableSet {ω | capTime t (τ ω) = i} := by
  have he : {ω | capTime t (τ ω) = i} = {ω | min (↑t : WithTop ℝ≥0) (τ ω) = ↑i} := by
    ext ω
    simp only [mem_ofPred_eq, ← capTime_coe, WithTop.coe_eq_coe]
  rw [he]
  exact ξ.F.le i _ (((isStoppingTime_const ξ.F t).min hτ).measurableSet_eq i)

section Upper

variable (a : ℕ → ℝ≥0)

def upper (a : ℕ → ℝ≥0) (r : WithTop ℝ≥0) : ℕ → WithTop ℝ≥0
  | 0 => ⊤
  | n+1 => min (upper a r n) (if r ≤ ↑(a n) then ↑(a n) else ⊤)

theorem le_upper (r : WithTop ℝ≥0) (n : ℕ) : r ≤ upper a r n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [upper]
    refine le_min ih ?_
    split <;> simp_all

theorem upper_antitone (r : WithTop ℝ≥0) : Antitone (upper a r) :=
  antitone_nat_of_succ_le fun n => by rw [upper]; exact min_le_left _ _

theorem upper_stopping (hτ : IsStoppingTime ξ.F τ) (n : ℕ) :
    IsStoppingTime ξ.F (fun ω => upper a (τ ω) n) := by
  induction n with
  | zero => intro i; simp only [upper, MeasurableSet.const]
  | succ n ih =>
    refine ih.min (π := fun ω => if τ ω ≤ ↑(a n) then ↑(a n) else ⊤) ?_
    intro i
    by_cases h : a n ≤ i
    · rw [show {ω | (if τ ω ≤ ↑(a n) then ↑(a n) else (⊤ : WithTop ℝ≥0)) ≤ ↑i} =
        {ω | τ ω ≤ ↑(a n)} from by
          ext ω
          simp only [mem_ofPred_eq]
          split
          · next hω => exact iff_of_true (WithTop.coe_le_coe.mpr h) hω
          · next hω => exact iff_of_false (WithTop.coe_lt_top i).not_ge hω]
      exact ξ.F.mono h _ (hτ _)
    · rw [show {ω | (if τ ω ≤ ↑(a n) then ↑(a n) else (⊤ : WithTop ℝ≥0)) ≤ ↑i} =
        ∅ from by
          ext ω
          simp only [mem_ofPred_eq]
          split
          · exact iff_of_false (fun e => h (WithTop.coe_le_coe.mp e)) (notMem_empty ω)
          · exact iff_of_false (WithTop.coe_lt_top i).not_ge (notMem_empty ω)]
      exact @MeasurableSet.empty Ω (ξ.F i)

omit [MeasurableSpace Ω] in
theorem upper_finite (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (range fun ω => upper a (τ ω) n).Finite := by
  induction n with
  | zero =>
    exact (finite_singleton (⊤ : WithTop ℝ≥0)).subset (by rintro _ ⟨ω,rfl⟩; rfl)
  | succ n ih =>
    refine ((ih.insert ↑(a n)).insert ⊤).subset ?_
    rintro _ ⟨ω,rfl⟩
    dsimp only
    rw [upper]
    rcases min_choice (upper a (τ ω) n) (if τ ω ≤ ↑(a n) then ↑(a n) else ⊤) with e|e
    · rw [e]
      exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self ω))
    · rw [e]
      split
      · exact mem_insert_of_mem _ (mem_insert _ _)
      · exact mem_insert _ _

theorem upper_tendsto (ha : DenseRange a) (r : WithTop ℝ≥0) (t : ℝ≥0) :
    Tendsto (fun j => capTime t (upper a r j)) atTop (𝓝[≥] (capTime t r)) := by
  have hl : ∀ n, capTime t r ≤ capTime t (upper a r n) :=
    fun n => capTime_mono t (le_upper a r n)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,
    Eventually.of_forall hl⟩
  · exact fun _ h => Eventually.of_forall fun n => h.trans_le (hl n)
  · intro b hb
    by_cases h : t < b
    · exact Eventually.of_forall fun n => (capTime_le t _).trans_lt h
    have hr : r < ↑b := by
      have he := WithTop.coe_lt_coe.mpr hb
      rw [capTime_coe, min_lt_iff] at he
      exact he.resolve_left (fun hc => h (WithTop.coe_lt_coe.mp hc))
    cases hr' : r with
    | top => rw [hr'] at hr; exact (not_top_lt hr).elim
    | coe s =>
      rw [hr',WithTop.coe_lt_coe] at hr
      obtain ⟨_,⟨k,rfl⟩,hs,hb'⟩ := ha.exists_between hr
      filter_upwards [eventually_ge_atTop (k+1)] with j hj
      apply WithTop.coe_lt_coe.mp
      rw [capTime_coe]
      refine ((min_le_right _ _).trans (upper_antitone a _ hj)).trans_lt ?_
      rw [upper, ite_eq_left (WithTop.coe_le_coe.mpr hs.le)]
      exact (min_le_right _ _).trans_lt (WithTop.coe_lt_coe.mpr hb')

end Upper
end LevyIntegration.Noise
