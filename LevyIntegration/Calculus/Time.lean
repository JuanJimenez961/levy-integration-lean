module

public import LevyIntegration.Ito.RawProbability
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Extending the change-of-variables formula to all horizons

The clock and density of the continuous bracket are fixed independently of the horizon.
The jump remainder is summed over actual times, with the right endpoint included.
The default time measure is Lebesgue measure.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ℝ → ι → ℝ} {f : (ι → ℝ) → ℝ}
    {D : ι → ι → ℝ → ℝ} {Z : ℝ → ℝ} {T t : ℝ}

def hessianIntegrand (X : ℝ → ι → ℝ) (f : (ι → ℝ) → ℝ) (D : ι → ι → ℝ → ℝ)
    (i j : ι) (s : ℝ) :=
  hessian f (leftLim X s) (Pi.single i 1) (Pi.single j 1) * D i j s

def hessianIntegral (X : ℝ → ι → ℝ) (f : (ι → ℝ) → ℝ) (D : ι → ι → ℝ → ℝ)
    (t : ℝ) (μ : Measure ℝ := volume) :=
  (∑ i, ∑ j, ∫ s in Ioc 0 t, hessianIntegrand X f D i j s ∂μ) / 2

def HessianIntegrable (X : ℝ → ι → ℝ) (f : (ι → ℝ) → ℝ) (D : ι → ι → ℝ → ℝ) (t : ℝ)
    (μ : Measure ℝ := volume) : Prop :=
  ∀ i j, IntegrableOn (hessianIntegrand X f D i j) (Ioc 0 t) μ

/-- The stochastic integral of the gradient is Z. The formula includes
absolute summability of the residual jumps. -/
def ChangeOfVariables (X : ℝ → ι → ℝ) (f : (ι → ℝ) → ℝ)
    (D : ι → ι → ℝ → ℝ) (Z : ℝ → ℝ) (t : ℝ) (μ : Measure ℝ := volume) : Prop :=
  HasSum (fun s : Ioc 0 t => f (X s) - f (leftLim X s) -
    fderiv ℝ f (leftLim X s) (X s - leftLim X s))
    (f (X t) - f (X 0) - Z t - hessianIntegral X f D t μ)

variable {μ : Measure ℝ} [NullSingletonClass μ]

theorem HessianIntegrable.right (hi : HessianIntegrable X f D T μ) (ht : 0 ≤ t) (hT : t < T) :
    ContinuousWithinAt (fun u => hessianIntegral X f D u μ) (Ioi t) t := by
  unfold ContinuousWithinAt hessianIntegral
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have h := (hi i j).congr_set_ae Ioc_ae_eq_Icc.symm
  exact ((intervalIntegral.continuousOn_primitive h t ⟨ht,hT.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGT hT) (Icc_subset_Icc ht le_rfl))).tendsto

theorem partialSum_right {g : ℝ → ℝ} (hg : Summable ((Ioc 0 T).indicator g)) (hT : t < T) :
    ContinuousWithinAt (fun u => ∑' s, (Ioc 0 u).indicator g s) (Ioi t) t := by
  refine tendsto_tsum_of_dominated_convergence hg.norm ?_ ?_
  · intro s
    apply tendsto_const_nhds.congr'
    rcases le_or_gt s t with h|h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp [indicator,mem_Ioc,h,h.trans (show t < u from hu).le]
    · filter_upwards [Ico_mem_nhdsGT h] with u hu
      simp [indicator,mem_Ioc,not_le.mpr h,not_le.mpr hu.2]
  · filter_upwards [Icc_mem_nhdsGT hT] with u hu
    intro s
    by_cases hs : s ∈ Ioc 0 u
    · simp only [indicator_of_mem hs,indicator_of_mem (Ioc_subset_Ioc le_rfl hu.2 hs),le_refl]
    simp [hs]

theorem changeOfVariables_of_dense (hx : IsRightContinuous X) (hf : Continuous f)
    (hz : IsRightContinuous Z)
    (h : ∀ n : ℕ, 0 < denseSeq ℝ n →
      HessianIntegrable X f D (denseSeq ℝ n) μ ∧ ChangeOfVariables X f D Z (denseSeq ℝ n) μ)
    (ht : 0 ≤ t) : HessianIntegrable X f D t μ ∧ ChangeOfVariables X f D Z t μ := by
  obtain ⟨_,⟨k,rfl⟩,hk,_⟩ := (denseRange_denseSeq ℝ).exists_between (lt_add_one t)
  obtain ⟨hi,hs⟩ := h k (ht.trans_lt hk)
  refine ⟨fun i j => (hi i j).mono_set (Ioc_subset_Ioc le_rfl hk.le),?_⟩
  let g := fun s => nonlinear f (leftLim X s) (X s)
  have hg : Summable ((Ioc 0 (denseSeq ℝ k)).indicator g) :=
    ((hasSum_subtype_iff_indicator (f := g) (s := Ioc 0 (denseSeq ℝ k))).mp hs).summable
  have hm := hg.indicator (Ioc 0 t)
  rw [indicator_indicator,inter_eq_left.mpr (Ioc_subset_Ioc le_rfl hk.le)] at hm
  apply (hasSum_subtype_iff_indicator (f := g) (s := Ioc 0 t)).mpr
  rw [← show (∑' s, (Ioc 0 t).indicator g s) =
    f (X t) - f (X 0) - Z t - hessianIntegral X f D t μ from ?_]
  · exact hm.hasSum
  apply tendsto_nhds_unique_of_frequently_eq (partialSum_right hg hk).tendsto
    (((((hf.tendsto _).comp (hx t)).sub_const (f (X 0))).sub (hz t)).sub
      (hi.right ht hk).tendsto)
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ).exists_between (show t < u from hu)
  exact ⟨_,hsu hj,((hasSum_subtype_iff_indicator (f := g) (s := Ioc 0 (denseSeq ℝ j))).mp
    (h j (ht.trans_lt hj.1)).2).tsum_eq⟩

end LevyIntegration.Ito
