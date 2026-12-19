module

public import LevyIntegration.Process.Stopping

@[expose] public section

/-!
# Maximal bound from stopped probabilities

The minimum of the crossing times of a finite grid is a stopping time.
Right continuity allows passage to a countable dense set.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {X : ℝ≥0 → Ω → ℝ}

private theorem crossing_time (hX : Adapted ξ.F X) (a : ℕ → ℝ≥0)
    (T : ℝ≥0) (ε : ℝ) (k : ℕ) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ ∧ (∀ ω, τ ω ≤ ↑T) ∧
      (∀ ω, τ ω < ↑T → ε < |X (τ ω).untopA ω|) ∧
      (∀ ω i, i < k → a i < T → ε < |X (a i) ω| → τ ω < ↑T) := by
  induction k with
  | zero =>
    exact ⟨_,isStoppingTime_const ξ.F T, fun _ => le_rfl,
      fun _ h => (lt_irrefl _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨τ,hτ,hl,hw,hb⟩ := ih
    by_cases ht : a k < T
    · let σ : Ω → WithTop ℝ≥0 := fun ω => if ε < |X (a k) ω| then ↑(a k) else ⊤
      have hσ : IsStoppingTime ξ.F σ := by
        intro s
        by_cases hs : a k ≤ s
        · have he : {ω | σ ω ≤ ↑s} = {ω | ε < |X (a k) ω|} := by
            ext ω
            simp only [σ,mem_ofPred_eq]
            split
            · next hω => exact iff_of_true (WithTop.coe_le_coe.mpr hs) hω
            · next hω => exact iff_of_false (WithTop.coe_lt_top s).not_ge hω
          rw [he]
          exact ξ.F.mono hs _ (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX (a k))))
        · have he : {ω | σ ω ≤ ↑s} = ∅ := by
            ext ω
            simp only [σ,mem_ofPred_eq]
            split
            · exact iff_of_false (fun e => hs (WithTop.coe_le_coe.mp e)) (notMem_empty ω)
            · exact iff_of_false (WithTop.coe_lt_top s).not_ge (notMem_empty ω)
          rw [he]
          exact @MeasurableSet.empty Ω (ξ.F s)
      refine ⟨_, hτ.min hσ, fun ω => (min_le_left _ _).trans (hl ω), ?_, ?_⟩
      · intro ω
        rcases min_choice (τ ω) (σ ω) with h|h <;> rw [h]
        · exact hw ω
        · dsimp only [σ]
          split
          · next hω => exact fun _ => hω
          · exact fun htop => (not_top_lt htop).elim
      · intro ω i hki hti hei
        rcases Nat.lt_succ_iff_lt_or_eq.mp hki with h|rfl
        · exact (min_le_left _ _).trans_lt (hb ω i h hti hei)
        · apply (min_le_right _ _).trans_lt
          dsimp only [σ]
          rw [ite_eq_left hei]
          exact WithTop.coe_lt_coe.mpr hti
    · refine ⟨τ,hτ,hl,hw,?_⟩
      intro ω i hi hti hei
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact hb ω i h hti hei
      · exact (ht hti).elim

/-- A common probability bound at bounded stopping times bounds the event
of crossing before the horizon. No sample-path supremum is assumed measurable. -/
theorem maximal_lt (hX : Adapted ξ.F X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (n : ℕ) (ε : ℝ) (b : ℝ≥0∞)
    (h : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
      (∀ ω, τ ω ≤ ((n:ℝ≥0) : WithTop ℝ≥0)) → P {ω | ε < |X (τ ω).untopA ω|} ≤ b) :
    P {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω|} ≤ b := by
  let a := denseSeq ℝ≥0
  let S (k : ℕ) := {ω | ∃ i < k, a i < n ∧ ε < |X (a i) ω|}
  have hm : Monotone S := by
    intro i j hij ω
    rintro ⟨r,hi,h'⟩
    exact ⟨r,hi.trans_le hij,h'⟩
  have hd : {ω | ∃ t : ℝ≥0, t < n ∧ ε < |X t ω|} ≤ᵐ[P] ⋃ k, S k := by
    filter_upwards [hr] with ω hc
    rintro ⟨t,ht,he⟩
    have hmem : {s : ℝ≥0 | ε < |X s ω|} ∈ 𝓝[>] t :=
      (hc t).abs (lt_mem_nhds he)
    obtain ⟨c,hc',hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hmem
    obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min ht hc')
    exact mem_iUnion.mpr ⟨i+1,i,Nat.lt_succ_self _,(lt_min_iff.mp hj).1,
      hsub ⟨hi,(lt_min_iff.mp hj).2⟩⟩
  apply (measure_mono_ae hd).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun k => ?_
  obtain ⟨τ,hτ,ht,hw,hb⟩ := crossing_time hX a n ε k
  refine (measure_mono ?_).trans (h τ hτ ht)
  rintro ω ⟨i,hi,hi',he⟩
  exact hw ω (hb ω i hi hi' he)

end LevyIntegration.Noise
