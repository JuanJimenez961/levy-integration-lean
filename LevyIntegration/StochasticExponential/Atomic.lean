module

public import LevyIntegration.DoleansDade.Signed
public import LevyIntegration.Calculus.Time
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Absolutely convergent products in time order

The factors can be negative or zero. Telescoping finite products, followed
by dominated convergence, gives a linear jump equation without division.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

def LocalSum (g : ℝ → ℝ) : Prop := ∀ t, Summable ((Ioc 0 t).indicator g)

def product (g : ℝ → ℝ) (t : ℝ) := ∏' s, (1 + (Ioc 0 t).indicator g s)

@[simp] theorem product_zero (g : ℝ → ℝ) : product g 0 = 1 := by
  simp [product]

theorem product_subtype (g : ℝ → ℝ) (t : ℝ) :
    product g t = ∏' s : Ioc 0 t, (1 + g s) := by
  rw [product,tprod_subtype _ (fun s => 1 + g s)]
  apply tprod_congr
  intro s
  by_cases h : s ∈ Ioc 0 t <;> simp [h]

private theorem finite_product (g : ℝ → ℝ) (S : Finset ℝ) :
    (∏ s ∈ S, (1 + g s)) - 1 =
      ∑ s ∈ S, (∏ u ∈ S, (1 + (Iio s).indicator g u)) * g s := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have ha : a ∉ S := fun h' => lt_irrefl a (h a h')
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.prod_insert ha,
      indicator_of_notMem (show a ∉ Iio a by simp),add_zero,one_mul]
    have e : (∏ u ∈ S, (1 + (Iio a).indicator g u)) = ∏ u ∈ S, (1 + g u) :=
      Finset.prod_congr rfl fun u hu => by rw [indicator_of_mem (show u ∈ Iio a from h u hu)]
    rw [e,Finset.sum_congr (s₁ := S) (s₂ := S) rfl (g := fun s =>
      (∏ u ∈ S, (1 + (Iio s).indicator g u)) * g s) (by
        intro s hs
        rw [Finset.prod_insert ha,indicator_of_notMem (show a ∉ Iio s from
          not_lt.mpr (h s hs).le),add_zero,one_mul]),← ih]
    ring

private theorem prod_bound (hg : Summable g) (S : Finset ℝ) (s : ℝ) :
    ‖∏ u ∈ S, (1 + (Iio s).indicator g u)‖ ≤ Real.exp (∑' i, ‖g i‖) := by
  have hb : (∑ u ∈ S, ‖(Iio s).indicator g u‖) ≤ ∑' i, ‖g i‖ := by
    refine le_trans (Finset.sum_le_sum ?_) (hg.norm.sum_le_tsum S (fun _ _ => norm_nonneg _))
    intro u _
    by_cases h : u ∈ Iio s <;> simp [h]
  have h₁ := S.norm_prod_one_add_sub_one_le ((Iio s).indicator g)
  have h₂ := norm_le_norm_sub_add (∏ u ∈ S, (1 + (Iio s).indicator g u)) 1
  rw [norm_one] at h₂
  linarith [Real.exp_le_exp.mpr hb]

theorem product_hasSum (hg : Summable g) :
    HasSum (fun s => (∏' u, (1 + (Iio s).indicator g u)) * g s)
      ((∏' s, (1 + g s)) - 1) := by
  let F (S : Finset ℝ) (s : ℝ) :=
    (∏ u ∈ S, (1 + (Iio s).indicator g u)) * (S : Set ℝ).indicator g s
  let G (s : ℝ) := (∏' u, (1 + (Iio s).indicator g u)) * g s
  let C := Real.exp (∑' i, ‖g i‖)
  have ht (s : ℝ) : Tendsto (fun S => F S s) atTop (𝓝 (G s)) := by
    have h : Tendsto (fun S : Finset ℝ => ∏ u ∈ S, (1 + (Iio s).indicator g u))
        atTop (𝓝 (∏' u, (1 + (Iio s).indicator g u))) :=
      (Real.multipliable_one_add_of_summable (hg.indicator (Iio s))).hasProd
    apply (h.mul_const (g s)).congr'
    filter_upwards [eventually_ge_atTop ({s} : Finset ℝ)] with S hS
    simp [F,show s ∈ S from hS (by simp)]
  have hb (S : Finset ℝ) (s : ℝ) : ‖F S s‖ ≤ C * ‖g s‖ := by
    unfold F
    rw [norm_mul]
    apply mul_le_mul (prod_bound hg S s) _ (norm_nonneg _) (Real.exp_pos _).le
    by_cases h : s ∈ S <;> simp [h]
  have hs : Summable G := (hg.norm.mul_left C).of_norm_bounded
    (fun s => le_of_tendsto (ht s).norm (Eventually.of_forall fun S => hb S s))
  have h₁ := tendsto_tsum_of_dominated_convergence (hg.norm.mul_left C) ht
    (Eventually.of_forall hb)
  have h₂ : Tendsto (fun S : Finset ℝ => ∏ u ∈ S, (1 + g u))
      atTop (𝓝 (∏' u, (1 + g u))) := (Real.multipliable_one_add_of_summable hg).hasProd
  suffices h : (∑' s, G s) = (∏' u, (1 + g u)) - 1 from h ▸ hs.hasSum
  apply tendsto_nhds_unique h₁
  apply (h₂.sub_const 1).congr
  intro S
  rw [finite_product,tsum_eq_sum (s := S) (fun s hs => by simp [F,hs])]
  exact Finset.sum_congr rfl fun s hs => by simp [F,hs]

private theorem bound_indicator {u : ℝ} (hu : u ≤ T) (g : ℝ → ℝ) (s : ℝ) :
    ‖(Ioc 0 u).indicator g s‖ ≤ ‖(Ioc 0 T).indicator g s‖ := by
  by_cases hs : s ∈ Ioc 0 u
  · rw [indicator_of_mem hs,indicator_of_mem (Ioc_subset_Ioc le_rfl hu hs)]
  simp [hs]

theorem LocalSum.left (hg : LocalSum g) (t : ℝ) :
    Tendsto (product g) (𝓝[<] t) (𝓝 (∏' s, (1 + (Ioo 0 t).indicator g s))) := by
  refine tendsto_tprod_one_add_of_dominated_convergence (hg t).norm ?_ ?_
  · intro s
    apply tendsto_const_nhds.congr'
    rcases lt_or_ge s t with h|h
    · filter_upwards [Ioc_mem_nhdsLT h] with u hu
      simp [indicator,mem_Ioc,mem_Ioo,h,hu.1.le]
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [indicator,mem_Ioc,mem_Ioo,not_lt.mpr h,not_le.mpr ((show u < t from hu).trans_le h)]
  filter_upwards [self_mem_nhdsWithin] with u hu using bound_indicator (show u < t from hu).le g

theorem LocalSum.cadlag (hg : LocalSum g) : IsCadlag (product g) := by
  refine ⟨fun t => ?_,fun t => ⟨_,hg.left t⟩⟩
  refine tendsto_tprod_one_add_of_dominated_convergence (hg (t+1)).norm ?_ ?_
  · intro s
    apply tendsto_const_nhds.congr'
    rcases le_or_gt s t with h|h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp [indicator,mem_Ioc,h,h.trans (show t < u from hu).le]
    filter_upwards [Ico_mem_nhdsGT h] with u hu
    simp [indicator,mem_Ioc,not_le.mpr h,not_le.mpr hu.2]
  filter_upwards [Icc_mem_nhdsGT (lt_add_one t)] with u hu using bound_indicator hu.2 g

/-- The signed product solves the pure jump equation with its own left limit as weight. -/
theorem LocalSum.equation (hg : LocalSum g) (t : ℝ) :
    HasSum (fun s : Ioc 0 t => leftLim (product g) s * g s) (product g t - 1) := by
  apply (hasSum_subtype_iff_indicator (f := fun s => leftLim (product g) s * g s)).mpr
  convert product_hasSum (hg t) using 1
  all_goals try rfl
  funext s
  by_cases hs : s ∈ Ioc 0 t
  · have he : Iio s ∩ Ioc 0 t = Ioo 0 s := by
      ext x
      simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hs.2⟩⟩
    simp only [indicator_of_mem hs,leftLim_eq_of_tendsto (hg.left s),indicator_indicator,he]
  simp [hs]

end LevyIntegration.Exponential
