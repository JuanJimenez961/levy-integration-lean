module

public import LevyIntegration.StochasticExponential.Truncation
import all LevyIntegration.Ito.Grid
import all LevyIntegration.Ito.CovariationGrid
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Weighted increments of a series of jumps

The weight on the left is evaluated at the left limit. The weight on
the right is evaluated at the value after the jump, including at T.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

def cells (T : ℝ) (f : ℝ → ℝ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), f (itoNode T n i) (itoNode T n (i+1))

theorem cells_telescope (T : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    cells T (fun l r => f r - f l) n = f T - f 0 := by
  simpa only [cells,itoNode_zero,itoNode_last] using
    Finset.sum_range_sub (fun i => f (itoNode T n i)) (n+1)

theorem cadlag_bound (hx : IsCadlag X) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc 0 T, ‖X s‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  exact ⟨max K 0,le_max_right _ _,fun s hs => (hK _ ⟨s,hs,rfl⟩).trans (le_max_left _ _)⟩

private theorem Atomic.cells_eq (hx : Atomic X g) (hT : 0 < T) (F : ℝ → ℝ → ℝ) (n : ℕ) :
    cells T (fun l r => F l r * (X r - X l)) n =
      ∑' s : Ioc 0 T, F (itoNode T n (jumpIndex T n s))
        (itoNode T n (jumpIndex T n s + 1)) * g s := by
  let u := itoNode T n
  let f (i : ℕ) (s : Ioc 0 T) := F (u i) (u (i+1)) *
    (Ioc (u i) (u (i+1))).indicator g s
  let S := Finset.range (n+1)
  have h (i) (hi : i ∈ S) : HasSum (f i) (F (u i) (u (i+1)) * (X (u (i+1)) - X (u i))) := by
    have hi' := Finset.mem_range.mp hi
    have hl := (itoNode_mem hT hi'.le).1
    have hr := (itoNode_mem hT hi').2
    have hs := hx.increment hl ((itoNode_mono hT n) i.lt_succ_self).le
    have he : support ((Ioc (u i) (u (i+1))).indicator g) ⊆ Ioc 0 T :=
      (support_indicator_subset ..).trans (Ioc_subset_Ioc hl hr)
    exact ((hasSum_subtype_iff_of_support_subset he).mpr hs).mul_left _
  have he (s : Ioc 0 T) : F (u (jumpIndex T n s)) (u (jumpIndex T n s+1)) * g s =
      ∑ i ∈ S, f i s := by
    rw [Finset.sum_eq_single_of_mem _ (jumpIndex_spec n s).1]
    · unfold f
      rw [indicator_of_mem (jumpIndex_spec n s).2]
    intro i _ hi
    unfold f
    rw [indicator_of_notMem (fun hm => hi (grid_cell_unique hT hm (jumpIndex_spec n s).2)),
      mul_zero]
  rw [tsum_congr he,Summable.tsum_finsetSum (fun i hi => (h i hi).summable)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).tsum_eq.symm

theorem Atomic.tagged (hx : Atomic X g) (hT : 0 < T) {U V : ℝ → ℝ}
    (hu : IsCadlag U) (hv : IsCadlag V) :
    Tendsto (cells T (fun l r => U l * V r * (X r - X l))) atTop
      (𝓝 (∑' s : Ioc 0 T, leftLim U s * V s * g s)) := by
  obtain ⟨K,hK,hk⟩ := cadlag_bound hu T
  obtain ⟨M,_,hm⟩ := cadlag_bound hv T
  have hs := (hx T hT.le).summable.norm.mul_left (K*M)
  rw [funext (hx.cells_eq hT (fun l r => U l * V r))]
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro s
    obtain ⟨hl,hr⟩ := grid_enclosing_tendsto (fun n => (jumpIndex_spec n s).2)
    exact (((hu.tendsto_nhdsLT_leftLim s).comp hl).mul
      ((continuousWithinAt_Ioi_iff_Ici.mp (hv.isRightContinuous s)).tendsto.comp hr)).mul_const _
  apply Eventually.of_forall
  intro n s
  have hi := Finset.mem_range.mp (jumpIndex_spec n s).1
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hk _ (itoNode_mem hT hi.le))
    (hm _ (itoNode_mem hT hi)) (norm_nonneg _) hK) (norm_nonneg _)

end LevyIntegration.Exponential
