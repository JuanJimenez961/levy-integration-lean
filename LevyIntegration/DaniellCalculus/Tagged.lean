module

public import LevyIntegration.DaniellCalculus.Raw
import all LevyIntegration.Ito.Grid
import all LevyIntegration.Ito.CovariationGrid

@[expose] public section

/-! # Removing observable large increments from the raw matrix sums -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {ι : Type*} [Fintype ι] {V : ℝ → ι → ℝ} {k : ℕ → ℕ}
    {C : ContinuousBracket ι T} {a b : ℝ}

private theorem tag_converges {s : ℝ} {l : ℕ → ℝ}
    (h : Tendsto l atTop (𝓝[<] s)) (a b : ℝ) :
    ∀ᶠ n in atTop, l n ∈ Ico a b ↔ s ∈ Ioc a b := by
  have he (u : ℝ) : ∀ᶠ n in atTop, l n < u ↔ s ≤ u := by
    rcases le_or_gt s u with hsu|hsu
    · filter_upwards [h.eventually self_mem_nhdsWithin] with n hn
      exact iff_of_true ((show l n < s from hn).trans_le hsu) hsu
    filter_upwards [h.eventually (Ioo_mem_nhdsLT hsu)] with n hn
    exact iff_of_false hn.1.not_gt hsu.not_ge
  filter_upwards [he a,he b] with n ha hb
  rw [mem_Ico,mem_Ioc]
  exact and_congr (by simpa only [not_lt,not_le] using not_congr ha) hb

def taggedGrid (T : ℝ) (V : ℝ → ι → ℝ) (a b : ℝ) (g : (ι → ℝ) → (ι → ℝ) → ℝ) :=
  taggedSum T (cellValue T V g) ((Ico a b).indicator (fun _ => 1))

def taggedJump (T : ℝ) (V : ℝ → ι → ℝ) (a b : ℝ) (g : (ι → ℝ) → (ι → ℝ) → ℝ)
    (s : Ioc 0 T) := (Ioc a b).indicator (fun _ => jumpValue T V g s) s

theorem taggedGrid_limit (hx : IsCadlag V) (hT : 0 < T) (a b : ℝ)
    {g : (ι → ℝ) → (ι → ℝ) → ℝ} (hg : Continuous (uncurry g))
    {δ : ℝ} (hd : 0 < δ) (hz : ∀ x y, ‖y-x‖ < δ → g x y = 0) :
    Tendsto (taggedGrid T V a b g) atTop (𝓝 (∑' s, taggedJump T V a b g s)) := by
  obtain ⟨S,ρ,hρ,hu⟩ := controlled_cells hx T hd
  let F (n i : ℕ) := (Ico a b).indicator (fun _ => (1:ℝ)) (itoNode T n i) * cellValue T V g n i
  have ht (s : Ioc 0 T) : Tendsto (fun n => F n (jumpIndex T n s)) atTop
      (𝓝 (taggedJump T V a b g s)) := by
    obtain ⟨hl,hr⟩ := grid_enclosing_tendsto (fun n => (jumpIndex_spec n s).2)
    have h' := (hg.tendsto _).comp (((hx.tendsto_nhdsLT_leftLim s).comp hl).prodMk_nhds
      ((continuousWithinAt_Ioi_iff_Ici.mp (hx.isRightContinuous s)).tendsto.comp hr))
    by_cases hs : (s:ℝ) ∈ Ioc a b
    · rw [taggedJump,indicator_of_mem hs]
      apply h'.congr'
      filter_upwards [tag_converges hl a b] with n hn
      dsimp only [F]
      rw [indicator_of_mem (hn.mpr hs),one_mul]
      rfl
    rw [taggedJump,indicator_of_notMem hs]
    apply tendsto_const_nhds.congr'
    filter_upwards [tag_converges hl a b] with n hn
    dsimp only [F]
    rw [indicator_of_notMem (mt hn.mp hs),zero_mul]
  have ho : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1), i ∉ S.image (jumpIndex T n) → F n i = 0 := by
    filter_upwards [(itoMesh_tendsto T).eventually (gt_mem_nhds hρ)] with n hn
    intro i hi h
    have hle := Finset.mem_range.mp hi
    unfold F cellValue
    apply mul_eq_zero_of_right
    apply hz
    refine hu _ _ (itoNode_mem hT hle.le).1 ((itoNode_mono hT n) (Nat.lt_succ_self i)).le
      (itoNode_mem hT hle).2 ?_ ?_
    · rwa [itoNode_succ,add_sub_cancel_left]
    exact fun s hs hmem => h (Finset.mem_image.mpr
      ⟨s,hs,grid_cell_unique hT (jumpIndex_spec n s).2 hmem⟩)
  have hout : ∀ s ∉ S, taggedJump T V a b g s = 0 := by
    intro s hs
    apply tendsto_nhds_unique_of_eventuallyEq (ht s) tendsto_const_nhds
    filter_upwards [ho,jumpIndex_injective (insert s S)] with n hn hi
    apply hn _ (jumpIndex_spec n s).1
    intro he
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp he
    have e : u = s := hi (by simp [hu]) (by simp) he
    exact hs (e ▸ hu)
  rw [tsum_eq_sum hout]
  apply (tendsto_finsetSum S fun s _ => ht s).congr'
  filter_upwards [ho,jumpIndex_injective S] with n hn hi
  exact ((Finset.sum_image (f := F n) hi).symm.trans
    (Finset.sum_subset (jumpIndex_subset T n S) hn))

end LevyIntegration.Ito
