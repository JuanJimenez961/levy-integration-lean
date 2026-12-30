module

public import LevyIntegration.Process.Cadlag

@[expose] public section

/-! # Common time restrictions and path properties for sums of processes -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}

open TopologicalSpace

omit m in
theorem upTo_initial (H : Field d Ω) : upTo 0 H = 0 := by
  funext z
  simp [upTo,indicator,show ¬(0 < z.1.1 ∧ z.1.1 ≤ 0) from fun h => h.1.not_ge h.2]

theorem rightContinuous_left {Z : ℝ≥0 → Ω → ℝ}
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (X+Z) t ω))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω) := by
  filter_upwards [hr,hc] with ω hω h
  intro t
  have he : (fun s => (X + Z) s ω) - (fun s => Z s ω) = fun s => X s ω := by
    funext s
    simp
  rw [← he]
  exact (hω t).sub h.continuousWithinAt

theorem rightContinuous_ae_eq (heq : ∀ t, X t =ᵐ[P] Y t)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [hr,hs,ae_all_iff.mpr (fun j => heq (denseSeq ℝ≥0 j))]
    with ω hω hω' he
  intro t
  apply tendsto_nhds_unique_of_frequently_eq (hω t).tendsto (hω' t).tendsto
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
  exact ⟨_,hsub hj,he j⟩

end LevyIntegration.Noise
