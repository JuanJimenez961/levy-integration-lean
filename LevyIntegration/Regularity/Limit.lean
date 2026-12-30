module

public import LevyIntegration.Regularity.Oscillation

@[expose] public section

/-! # Dense one-sided limits from countably many upcrossing tests -/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Regularity

variable {x f g : ℝ≥0 → ℝ} {a b u v : ℝ} {s t : ℝ≥0} {S : Finset ℝ≥0}

open MaximalInequality

structure Controlled (x : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop where
  bounded : ∃ C : ℝ, ∀ s ∈ points, s ≤ t → |x s| ≤ C
  tests : ∀ p q : ℚ, p < q → ∃ F G : ℕ → ℝ≥0 → ℝ,
    (∀ n, Tracks x p q (sampleTimes t n) (F n) (G n)) ∧ ¬ Tendsto (fun n => F n t) atTop atTop

variable {U : Set ℝ≥0}

theorem Controlled.cannot_separate (hx : Controlled x t) (hs : s < t)
    (hu : U = Ioi s ∨ U = Iio s) (ha : MapClusterPt a (𝓝[U ∩ points] s) x)
    (hb : MapClusterPt b (𝓝[U ∩ points] s) x) : ¬ a < b := by
  intro hab
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hab
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp'
  obtain ⟨F,G,h,hn⟩ := hx.tests p q (by exact_mod_cast hq)
  exact hn (oscillate h hs hq hu
    ((ha.frequently (gt_mem_nhds hp)).mono fun _ h' => h'.le)
    ((hb.frequently (lt_mem_nhds hq')).mono fun _ h' => h'.le))

theorem Controlled.limit (hx : Controlled x t) (hs : s < t)
    (hu : U = Ioi s ∨ U = Iio s) : ∃ c, Tendsto x (𝓝[U ∩ points] s) (𝓝 c) := by
  by_cases h : 𝓝[U ∩ points] s = ⊥
  · rw [h]
    exact ⟨0,tendsto_bot⟩
  have := neBot_iff.mpr h
  obtain ⟨C,hc⟩ := hx.bounded
  have hf : ∀ᶠ y in 𝓝[U ∩ points] s, x y ∈ Icc (-C) C := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)]
      with y hy hys
    exact abs_le.mp (hc y hy.2 hys.le)
  obtain ⟨c,_,ha⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hf.frequently
  exact ⟨c,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hf fun _ _ hb =>
    le_antisymm (le_of_not_gt (hx.cannot_separate hs hu ha hb))
      (le_of_not_gt (hx.cannot_separate hs hu hb ha))⟩

theorem right_neBot (s : ℝ≥0) : (𝓝[Ioi s ∩ points] s).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,mem_closure_iff]
  intro V hv hs
  obtain ⟨t,ht,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hs))
  obtain ⟨y,hy,hys⟩ := points_dense.exists_between ht
  exact ⟨y,hsub hys,hys.1,hy⟩

/-- Evaluate the right limit through a fixed countable dense set. -/
def version (x : ℝ≥0 → ℝ) (s : ℝ≥0) := limUnder (𝓝[Ioi s ∩ points] s) x

theorem right_limit (hx : ∀ n : ℕ, Controlled x n) (s : ℝ≥0) :
    Tendsto x (𝓝[Ioi s ∩ points] s) (𝓝 (version x s)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨c,hc⟩ := (hx n).limit hn (.inl rfl)
  let _ := right_neBot s
  rw [version,hc.limUnder_eq]
  exact hc

theorem version_limit (hx : ∀ n : ℕ, Controlled x n) (hu : IsOpen U)
    (h : Tendsto x (𝓝[U ∩ points] s) (𝓝 a)) : Tendsto (version x) (𝓝[U] s) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := (eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp h (ε/2) (by positivity))).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hp] with r hr hr'
  have := right_neBot r
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← Metric.mem_closedBall]
  apply Metric.isClosed_closedBall.mem_of_tendsto (right_limit hx r)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hr',
    eventually_nhdsWithin_of_eventually_nhds (hu.eventually_mem hr),self_mem_nhdsWithin]
    with y hy hU hy'
  exact Metric.mem_closedBall.mpr (hy ⟨hU,hy'.2⟩).le

theorem version_cadlag (hx : ∀ n : ℕ, Controlled x n) : IsCadlag (version x) := by
  refine ⟨fun s => version_limit hx isOpen_Ioi (right_limit hx s),fun s => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨c,hc⟩ := (hx n).limit hn (.inr rfl)
  exact ⟨c,version_limit hx isOpen_Iio hc⟩

end LevyIntegration.Regularity
