module

public import LevyIntegration.Process.Adapted

@[expose] public section

/-!
# Sample paths of the cutoff integrals

On each bounded time interval the three terms in a cutoff integral are
ordinary integrals of integrable functions. Dominated convergence gives
right continuity, and the left limit omits the terminal time slice.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

private def restrictTime {α : Type*} (r : α → ℝ) (f : α → ℝ) (s : ℝ≥0) : α → ℝ :=
  {x | 0 < r x ∧ r x ≤ s}.indicator f

private theorem time_cadlag {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r f : α → ℝ} (hr : Measurable r) (hf : Integrable f μ) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => ∫ x, restrictTime r f s x ∂μ) (Ici t) t ∧
    ∃ l, Tendsto (fun s => ∫ x, restrictTime r f s x ∂μ) (𝓝[<] t) (𝓝 l) := by
  have hd {L : Filter ℝ≥0} [L.IsCountablyGenerated] {g : α → ℝ}
      (h : ∀ x, ∀ᶠ s in L, restrictTime r f s x = g x) :
      Tendsto (fun s => ∫ x, restrictTime r f s x ∂μ) L (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := restrictTime r f)
      (fun x => ‖f x‖) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) hf.norm
      (ae_of_all _ fun x => tendsto_const_nhds.congr' ((h x).mono fun _ he => he.symm))
    · exact (hf.indicator ((measurableSet_lt measurable_const hr).inter
        (measurableSet_le hr measurable_const))).aestronglyMeasurable
    · exact norm_indicator_le_norm_self _ _
  constructor
  · apply hd (L := 𝓝[≥] t) (g := restrictTime r f t)
    intro x
    by_cases h : r x ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [restrictTime, indicator, h, h.trans (NNReal.coe_le_coe.mpr hs)]
    · have ht : Tendsto (fun s : ℝ≥0 => (s:ℝ)) (𝓝[≥] t) (𝓝 (t:ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds NNReal.continuous_coe.continuousAt
      filter_upwards [ht.eventually_lt_const (lt_of_not_ge h)] with s hs
      simp [restrictTime, h, not_le.mpr hs]
  · refine ⟨_, hd (L := 𝓝[<] t) (g := {x | 0 < r x ∧ r x < t}.indicator f) ?_⟩
    intro x
    by_cases h : r x < t
    · have ht : Tendsto (fun s : ℝ≥0 => (s:ℝ)) (𝓝[<] t) (𝓝 (t:ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds NNReal.continuous_coe.continuousAt
      filter_upwards [ht.eventually_const_lt h] with s hs
      simp [restrictTime, indicator, h, hs.le]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' := lt_of_lt_of_le (NNReal.coe_lt_coe.mpr (show s < t from hs)) (le_of_not_gt h)
      simp [restrictTime, h, not_le.mpr hs']

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω}

private theorem cutoff_cadlag {ω : Ω} (j : ℕ)
    (hd : Integrable (fun y => ξ.drift (H (y,ω))) (base d))
    (hn : Integrable (fun a => above j (H (a.1,ω) * a.2)) (ξ.N ω))
    (hc : Integrable (fun a => χ (above j (H (a.1,ω) * a.2))) ξ.intensity) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => ξ.approx (upTo s H) j ω) (Ici t) t ∧
    ∃ l, Tendsto (fun s => ξ.approx (upTo s H) j ω) (𝓝[<] t) (𝓝 l) := by
  have he (s : ℝ≥0) : ξ.approx (upTo s H) j ω =
      (∫ y, restrictTime Prod.fst (fun x => ξ.drift (H (x,ω))) s y ∂base d) +
      (∫ a, restrictTime (fun z => z.1.1)
        (fun b => above j (H (b.1,ω)*b.2)) s a ∂ξ.N ω) -
      (∫ a, restrictTime (fun z => z.1.1)
        (fun b => χ (above j (H (b.1,ω)*b.2))) s a ∂ξ.intensity) := by
    unfold approx
    congr 1
    · congr 1
      · apply integral_congr_ae
        filter_upwards with y
        by_cases h : 0 < y.1 ∧ y.1 ≤ (s:ℝ)
        · simp [upTo, restrictTime, h]
        · simp [upTo, restrictTime, h, drift, χ]
      · apply integral_congr_ae
        filter_upwards with a
        by_cases h : 0 < a.1.1 ∧ a.1.1 ≤ (s:ℝ) <;> simp [upTo, restrictTime, h, above]
    · apply integral_congr_ae
      filter_upwards with a
      by_cases h : 0 < a.1.1 ∧ a.1.1 ≤ (s:ℝ) <;> simp [upTo, restrictTime, h, above, χ]
  obtain ⟨hd',l₁,hl₁⟩ := time_cadlag measurable_fst hd t
  obtain ⟨hn',l₂,hl₂⟩ := time_cadlag measurable_fst.fst hn t
  obtain ⟨hc',l₃,hl₃⟩ := time_cadlag measurable_fst.fst hc t
  simp_rw [he]
  exact ⟨(hd'.add hn').sub hc', l₁ + l₂ - l₃, (hl₁.add hl₂).sub hl₃⟩

/-- On one event of probability one every cutoff has right continuous paths
with left limits. Local admissibility suffices on the whole time axis. -/
theorem LocallyAdmissible.approx_cadlag (ha : ξ.LocallyAdmissible H) (hH : ξ.Predictable H) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ t : ℝ≥0,
    ContinuousWithinAt (fun s => ξ.approx (upTo s H) j ω) (Ici t) t ∧
    ∃ l, Tendsto (fun s => ξ.approx (upTo s H) j ω) (𝓝[<] t) (𝓝 l) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => (hH.upTo n).finite (ha n))] with ω hω
  intro j t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  obtain ⟨hd,hint⟩ := hω n
  obtain ⟨hr,l,hl⟩ := cutoff_cadlag j hd (hint j).1 (hint j).2 t
  have he : (fun s => ξ.approx (upTo s H) j ω) =ᶠ[𝓝 t]
      (fun s => ξ.approx (upTo s (upTo n H)) j ω) := by
    filter_upwards [eventually_lt_nhds hn] with s hs
    have he' : upTo s H = upTo s (upTo n H) := by
      apply Set.indicator_congr
      intro z hz
      exact (indicator_of_mem (show z ∈ {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ ((n:ℝ≥0):ℝ)}
        from ⟨hz.1,hz.2.trans (NNReal.coe_le_coe.mpr hs.le)⟩) H).symm
    exact congrArg (fun G => ξ.approx G j ω) he'
  exact ⟨hr.congr_of_eventuallyEq_of_mem (he.filter_mono nhdsWithin_le_nhds) (self_mem_Ici),
    l, hl.congr' (he.symm.filter_mono nhdsWithin_le_nhds)⟩

/-- The same conclusion in Mathlib's path notation. -/
theorem LocallyAdmissible.approx_isCadlag (ha : ξ.LocallyAdmissible H)
    (hH : ξ.Predictable H) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, IsCadlag (fun s => ξ.approx (upTo s H) j ω) := by
  filter_upwards [ha.approx_cadlag hH] with ω hω
  intro j
  exact ⟨fun t => (hω j t).1.mono Ioi_subset_Ici_self, fun t => (hω j t).2⟩

end LevyIntegration.Noise
