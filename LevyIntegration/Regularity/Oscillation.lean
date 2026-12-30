module

public import LevyIntegration.Regularity.Crossings

@[expose] public section

/-! # One-sided oscillation forces unbounded trading proceeds -/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Regularity

variable {x f g : ℝ≥0 → ℝ} {a b u v : ℝ} {s t : ℝ≥0} {S : Finset ℝ≥0}

open MaximalInequality

def points := range (denseSeq ℝ≥0)

theorem points_dense : Dense points := denseRange_denseSeq ℝ≥0

/-- Finite samples eventually see each point of the chosen dense set. -/
theorem eventually_sample (hs : s ∈ points) (hst : s ≤ t) :
    ∀ᶠ n in atTop, s ∈ sampleTimes t n := by
  obtain ⟨i,rfl⟩ := hs
  filter_upwards [eventually_gt_atTop i] with n hn
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn),hst⟩)

variable {F G : ℕ → ℝ≥0 → ℝ} {r : ℝ≥0}
    (h : ∀ n, Tracks x a b (sampleTimes t n) (F n) (G n))

include h in
theorem oscillate_right
    (hl : ∃ᶠ s in 𝓝[Ioi r ∩ points] r, x s ≤ a)
    (hh : ∃ᶠ s in 𝓝[Ioi r ∩ points] r, b ≤ x s)
    (k : ℕ) (s : ℝ≥0) (hs : r < s) (hst : s ≤ t) :
    ∀ᶠ n in atTop, (k:ℝ)*(b-a) ≤ F n s := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact Eventually.of_forall fun n => (h n).nonneg _
  | succ k ih =>
    obtain ⟨j,⟨⟨hj,hj'⟩,hjs⟩,hhi⟩ := frequently_iff.mp hh
      (inter_mem self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)))
    obtain ⟨i,⟨⟨hi,hi'⟩,hij⟩,hlo⟩ := frequently_iff.mp hl
      (inter_mem self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hj)))
    have hjt := (le_of_lt hjs).trans hst
    have hit := (le_of_lt hij).trans hjt
    filter_upwards [ih i hi hit,eventually_sample hi' hit,eventually_sample hj' hjt]
      with n hn hu hv
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left hn _).trans (((h n).cross hu hv (le_of_lt hij) hlo hhi).trans
      ((h n).lower (le_of_lt hjs)))

include h in
theorem oscillate_left (hr : r ≤ t)
    (hl : ∃ᶠ s in 𝓝[Iio r ∩ points] r, x s ≤ a)
    (hh : ∃ᶠ s in 𝓝[Iio r ∩ points] r, b ≤ x s)
    (k : ℕ) (s : ℝ≥0) (hs : s < r) :
    ∀ᶠ n in atTop, F n s + (k:ℝ)*(b-a) ≤ F n t := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact Eventually.of_forall fun n => (h n).lower (hs.le.trans hr)
  | succ k ih =>
    obtain ⟨i,⟨⟨hi,hi'⟩,hsi⟩,hlo⟩ := frequently_iff.mp hl
      (inter_mem self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hs)))
    obtain ⟨j,⟨⟨hj,hj'⟩,hij⟩,hhi⟩ := frequently_iff.mp hh
      (inter_mem self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hi)))
    filter_upwards [ih j hj,eventually_sample hi' ((le_of_lt hi).trans hr),
      eventually_sample hj' ((le_of_lt hj).trans hr)] with n hn hu hv
    have hx := (h n).cross hu hv (le_of_lt hij) hlo hhi
    have hf := (h n).lower (le_of_lt hsi)
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

include h in
theorem oscillate (hr : r < t) (hab : a < b)
    {U : Set ℝ≥0} (hu : U = Ioi r ∨ U = Iio r)
    (hl : ∃ᶠ s in 𝓝[U ∩ points] r, x s ≤ a)
    (hh : ∃ᶠ s in 𝓝[U ∩ points] r, b ≤ x s) :
    Tendsto (fun n => F n t) atTop atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(b-a))
  have hc := ((div_lt_iff₀ (sub_pos.mpr hab)).mp hk).le
  rcases hu with rfl|rfl
  · exact (oscillate_right h hl hh k t hr le_rfl).mono fun _ hn => hc.trans hn
  obtain ⟨s,⟨hs,_⟩,_⟩ := frequently_iff.mp hl self_mem_nhdsWithin
  filter_upwards [oscillate_left h hr.le hl hh k s hs] with n hn
  exact hc.trans ((le_add_of_nonneg_left ((h n).nonneg s)).trans hn)

end LevyIntegration.Regularity
