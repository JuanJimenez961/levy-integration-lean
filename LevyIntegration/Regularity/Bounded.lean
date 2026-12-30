module

public import LevyIntegration.Regularity.Tight

@[expose] public section

/-! # Local boundedness on a deterministic dense set before regularization -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open MaximalInequality TopologicalSpace

theorem IsProcess.bounded_dense (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ s ∈ range (denseSeq ℝ≥0), s ≤ t → |X s ω| ≤ C := by
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto'
    ((hx.value t).integrable.scale hd (hx.predictable.upTo t)) fun k => ?_)
  let A := fun n => {ω | ∃ s ∈ sampleTimes t n, (k:ℝ)+1 ≤ |X s ω|}
  have hm : Monotone A := by
    rintro i j hij ω ⟨s,hs,h⟩
    have hsub : sampleTimes t i ⊆ sampleTimes t j := Finset.insert_subset_insert t
      (Finset.filter_subset_filter _ (Finset.image_mono _ (Finset.range_mono hij)))
    exact ⟨s,hsub hs,h⟩
  refine (measure_mono (t := ⋃ i, A i) ?_).trans ?_
  · intro ω hω
    by_contra h
    refine hω ⟨(k:ℝ)+1,?_⟩
    rintro _ ⟨i,rfl⟩ ht
    exact le_of_not_gt fun hu => h (mem_iUnion.mpr ⟨i+1,_,Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        (Nat.lt_succ_self i)),ht⟩),hu.le⟩)
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨τ,hτ,hf,_,hw⟩ := first_hit_finite ha (sampleTimes_le t n) 1 (ENNReal.ofReal (k+1:ℝ))
  simp only [ENNReal.rpow_one,Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at hw
  have hv := hx.stopped_countable hd hl hτ hf.countable
  refine (measure_mono ?_).trans
    ((hv.value t).tail hd (hv.predictable.upTo t) (upTo_stopAt_le τ H t) k)
  exact fun ω hω => hw ω hω

end SimpleRule
end LevyIntegration.Noise
