module

public import LevyIntegration.StochasticExponential.Series
import all LevyIntegration.Ito.Grid
import all LevyIntegration.Ito.CovariationGrid
import Mathlib.Analysis.Normed.Ring.InfiniteProd

@[expose] public section

/-! # Approximating signed jump products by observable grid products

For a continuous factor equal to one near zero only finitely many cells
matter on a compact interval. Removing that cutoff requires only summable
squared jumps. No stopping-time enumeration of the jumps is needed.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

def pathDelta (X : ℝ → ℝ) (s : ℝ) := X s - leftLim X s

def factors (X : ℝ → ℝ) (s : ℝ) := ddFactor (pathDelta X s) - 1

def SquareJumps (X : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Summable (fun s : Ioc 0 t => pathDelta X s ^ 2)

theorem SquareJumps.factors (hs : SquareJumps X) : LocalSum (factors X) :=
  LocalSum.of_subtype fun t ht => (ddFactor_signed (hs t ht)).1.of_norm

theorem product_eq_zero_iff (hs : SquareJumps X) (ht : 0 < t) :
    product (factors X) t = 0 ↔ ∃ s ∈ Ioc 0 t, pathDelta X s = -1 := by
  rw [product_subtype]
  simpa [factors] using (ddFactor_signed (hs t ht)).2.2

def gridProduct (T : ℝ) (X f : ℝ → ℝ) (n : ℕ) :=
  ∏ i ∈ Finset.range (n+1), f (X (itoNode T n (i+1)) - X (itoNode T n i))

theorem gridProduct_limit (hx : IsCadlag X) (hT : 0 < T) {f : ℝ → ℝ} (hf : Continuous f)
    {δ : ℝ} (hd : 0 < δ) (h₁ : ∀ x, ‖x‖ < δ → f x = 1) :
    Tendsto (gridProduct T X f) atTop (𝓝 (∏' s : Ioc 0 T, f (pathDelta X s))) := by
  obtain ⟨S,ρ,hρ,hu⟩ := controlled_cells hx T hd
  let F (n i : ℕ) := f (X (itoNode T n (i+1)) - X (itoNode T n i))
  have ht (s : Ioc 0 T) : Tendsto (fun n => F n (jumpIndex T n s)) atTop
      (𝓝 (f (pathDelta X s))) := by
    obtain ⟨hl,hr⟩ := grid_enclosing_tendsto (fun n => (jumpIndex_spec n s).2)
    exact (hf.tendsto _).comp
      (((continuousWithinAt_Ioi_iff_Ici.mp (hx.isRightContinuous s)).tendsto.comp hr).sub
        ((hx.tendsto_nhdsLT_leftLim s).comp hl))
  have ho : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1), i ∉ S.image (jumpIndex T n) → F n i = 1 := by
    filter_upwards [(itoMesh_tendsto T).eventually (gt_mem_nhds hρ)] with n hn
    intro i hi h
    have hle := Finset.mem_range.mp hi
    apply h₁
    refine hu _ _ (itoNode_mem hT hle.le).1 ((itoNode_mono hT n) (Nat.lt_succ_self i)).le
      (itoNode_mem hT hle).2 ?_ ?_
    · rwa [itoNode_succ,add_sub_cancel_left]
    exact fun s hs hmem => h (Finset.mem_image.mpr
      ⟨s,hs,grid_cell_unique hT (jumpIndex_spec n s).2 hmem⟩)
  have hout : ∀ s ∉ S, f (pathDelta X s) = 1 := by
    intro s hs
    apply tendsto_nhds_unique_of_eventuallyEq (ht s) tendsto_const_nhds
    filter_upwards [ho,jumpIndex_injective (insert s S)] with n hn hi
    apply hn _ (jumpIndex_spec n s).1
    intro he
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp he
    have e : u = s := hi (by simp [hu]) (by simp) he
    exact hs (e ▸ hu)
  rw [tprod_eq_prod hout]
  apply (tendsto_finsetProd S fun s _ => ht s).congr'
  filter_upwards [ho,jumpIndex_injective S] with n hn hi
  exact ((Finset.prod_image (f := F n) hi).symm.trans
    (Finset.prod_subset (jumpIndex_subset T n S) hn))

def cut (j : ℕ) (x : ℝ) := min 1 (max 0 (((j:ℝ)+1) * ‖x‖ - 1))

def cutFactor (j : ℕ) (x : ℝ) := 1 + cut j x * (ddFactor x - 1)

theorem continuous_cutFactor (j : ℕ) : Continuous (cutFactor j) := by
  unfold cutFactor cut ddFactor
  fun_prop

theorem cutFactor_limit (hx : IsCadlag X) (hT : 0 < T) (j : ℕ) :
    Tendsto (gridProduct T X (cutFactor j)) atTop
      (𝓝 (∏' s : Ioc 0 T, cutFactor j (pathDelta X s))) := by
  refine gridProduct_limit hx hT (continuous_cutFactor j) (δ := 1 / ((j:ℝ)+1))
    (by positivity) ?_
  intro x h
  rw [lt_div_iff₀ (by positivity),mul_comm] at h
  rw [cutFactor,cut,max_eq_left (sub_nonpos.mpr h.le)]
  simp

theorem uncut_limit (hs : SquareJumps X) (hT : 0 < T) :
    Tendsto (fun j => ∏' s : Ioc 0 T, cutFactor j (pathDelta X s)) atTop
      (𝓝 (product (factors X) T)) := by
  rw [product_subtype]
  unfold cutFactor
  refine tendsto_tprod_one_add_of_dominated_convergence (ddFactor_signed (hs T hT)).1 ?_ ?_
  · intro s
    apply tendsto_const_nhds.congr'
    by_cases h : pathDelta X s = 0
    · simp [h,factors,ddFactor]
    obtain ⟨N,hN⟩ := exists_nat_gt (2 / ‖pathDelta X s‖)
    rw [div_lt_iff₀ (norm_pos_iff.mpr h)] at hN
    filter_upwards [eventually_ge_atTop N] with j hj
    have he : 1 ≤ ((j:ℝ)+1) * ‖pathDelta X s‖ - 1 := by
      have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (N:ℝ) ≤ j)
        (norm_nonneg (pathDelta X s))
      linarith [norm_nonneg (pathDelta X s)]
    rw [cut,factors,min_eq_left (he.trans (le_max_right 0 _)),one_mul]
  apply Eventually.of_forall
  intro j s
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut j (pathDelta X s) by unfold cut; positivity)]
  exact min_le_left _ _

end LevyIntegration.Exponential
