module

public import LevyIntegration.StochasticExponential.Atomic
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Increments given by an absolutely convergent series of atoms -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

def Atomic (X g : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasSum (fun s : Ioc 0 t => g s) (X t - X 0)

theorem LocalSum.atomic (hg : LocalSum g) :
    Atomic (product g) (fun s => leftLim (product g) s * g s) := by
  intro t _
  rw [product_zero]
  exact hg.equation t

theorem Atomic.sum (h : Atomic X g) (ht : 0 ≤ t) :
    HasSum ((Ioc 0 t).indicator g) (X t - X 0) :=
  hasSum_subtype_iff_indicator.mp (h t ht)

theorem Atomic.localSum (h : Atomic X g) : LocalSum g := by
  intro t
  rcases le_total 0 t with ht|ht
  · exact (h.sum ht).summable
  simp [Ioc_eq_empty_of_le ht]

theorem Atomic.increment (h : Atomic X g) (ht : 0 ≤ t) (htT : t ≤ T) :
    HasSum ((Ioc t T).indicator g) (X T - X t) := by
  have he : (Ioc t T).indicator g = (Ioc 0 T).indicator g - (Ioc 0 t).indicator g := by
    funext s
    by_cases hs : s ≤ t
    · simp [indicator,mem_Ioc,hs,hs.trans htT,not_lt.mpr hs]
    have h' := lt_of_not_ge hs
    simp [indicator,mem_Ioc,hs,h',ht.trans_lt h']
  rw [he]
  have h₁ := (h.sum (ht.trans htT)).sub (h.sum ht)
  rw [sub_sub_sub_cancel_right] at h₁
  exact h₁

theorem LocalSum.norm (hg : LocalSum g) : LocalSum (fun t => ‖g t‖) := by
  intro t
  apply (hg t).norm.congr
  intro s
  by_cases h : s ∈ Ioc 0 t <;> simp [h]

theorem LocalSum.of_subtype (hg : ∀ t : ℝ, 0 < t → Summable (fun s : Ioc 0 t => g s)) :
    LocalSum g := by
  intro t
  rcases lt_or_ge 0 t with ht|ht
  · exact summable_subtype_iff_indicator.mp (hg t ht)
  simp [Ioc_eq_empty_of_le ht]

theorem LocalSum.mul_left (hg : LocalSum g) (hx : IsCadlag X) :
    LocalSum (fun s => leftLim X s * g s) := by
  apply LocalSum.of_subtype
  intro t _
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
    (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  apply ((summable_subtype_iff_indicator.mpr (hg t)).norm.mul_left B).of_norm_bounded
  intro s
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_of_tendsto (hx.tendsto_nhdsLT_leftLim s).norm
  filter_upwards [Ico_mem_nhdsLT s.property.1] with u hu
  exact hB _ ⟨u,⟨hu.1,hu.2.le.trans s.property.2⟩,rfl⟩

theorem atomic_of_dense (hx : IsRightContinuous X)
    (h : ∀ n : ℕ, 0 < TopologicalSpace.denseSeq ℝ n →
      HasSum (fun s : Ioc 0 (TopologicalSpace.denseSeq ℝ n) => g s)
        (X (TopologicalSpace.denseSeq ℝ n) - X 0)) : Atomic X g := by
  intro t ht
  obtain ⟨_,⟨k,rfl⟩,hk,_⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_between (lt_add_one t)
  have hg := (hasSum_subtype_iff_indicator (f := g)).mp (h k (ht.trans_lt hk))
  have hm := hg.summable.indicator (Ioc 0 t)
  rw [indicator_indicator,inter_eq_left.mpr (Ioc_subset_Ioc le_rfl hk.le)] at hm
  apply (hasSum_subtype_iff_indicator (f := g)).mpr
  suffices he : (∑' s, (Ioc 0 t).indicator g s) = X t - X 0 from he ▸ hm.hasSum
  apply tendsto_nhds_unique_of_frequently_eq (partialSum_right hg.summable hk).tendsto
    ((hx t).tendsto.sub_const (X 0))
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_between
    (show t < u from hu)
  exact ⟨_,hsu hj,((hasSum_subtype_iff_indicator (f := g)).mp (h j (ht.trans_lt hj.1))).tsum_eq⟩

end LevyIntegration.Exponential
