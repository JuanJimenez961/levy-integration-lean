module

public import LevyIntegration.StochasticExponential.Tagged
import all LevyIntegration.Ito.CovariationGrid

@[expose] public section

/-! # Left and right grid weights against an atomless clock -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

variable {μ : Measure ℝ}

theorem ae_left [NullSingletonClass μ] (hx : IsCadlag X) (T : ℝ) :
    ∀ᵐ s ∂(μ.restrict (Ioc 0 T)), leftLim X s = X s := by
  have h (n : ℕ) : ∀ᵐ s ∂(μ.restrict (Ioc 0 T)),
      ‖X s - leftLim X s‖ ≤ 1 / ((n:ℝ)+1) := by
    obtain ⟨S,ρ,hρ,hu⟩ := controlled_cells hx T
      (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
    have hc := ((S.finite_toSet.image Subtype.val).countable).ae_notMem μ
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hc] with s hs hS
    have ho : ∀ᶠ l in 𝓝[<] s, ∀ u ∈ S, (u:ℝ) ∉ Ioc l s := by
      apply S.eventually_all.mpr
      intro u hu'
      have hn : (u:ℝ) ≠ s := fun e => hS ⟨u,hu',e⟩
      rcases hn.lt_or_gt with h'|h'
      · filter_upwards [Ico_mem_nhdsLT h'] with l hl using fun h => h.1.not_ge hl.1
      exact Eventually.of_forall fun _ h => h'.not_ge h.2
    apply le_of_tendsto ((hx.tendsto_nhdsLT_leftLim s).const_sub (X s)).norm
    filter_upwards [ho,Ico_mem_nhdsLT hs.1,Ioo_mem_nhdsLT
      (show s-ρ < s by linarith)] with l hl hl' hd
    exact (hu l s hl'.1 hl'.2.le hs.2 (by linarith [hd.1]) hl).le
  filter_upwards [ae_all_iff.mpr h] with s hs
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hs))).symm

def primitive (μ : Measure ℝ) (g : ℝ → ℝ) (t : ℝ) := ∫ s in Ioc 0 t, g s ∂μ

@[simp] theorem primitive_zero (μ : Measure ℝ) (g : ℝ → ℝ) : primitive μ g 0 = 0 := by
  simp [primitive]

theorem primitive_diff (hg : IntegrableOn g (Ioc 0 T) μ) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T) :
    primitive μ g r - primitive μ g l = ∫ s in Ioc l r, g s ∂μ := by
  have hd : Disjoint (Ioc 0 l) (Ioc l r) := disjoint_left.mpr fun _ h k => h.2.not_gt k.1
  rw [primitive,primitive,← Ioc_union_Ioc_eq_Ioc hl hlr,
    setIntegral_union hd measurableSet_Ioc (hg.mono_set (Ioc_subset_Ioc le_rfl (hlr.trans hr)))
      (hg.mono_set (Ioc_subset_Ioc hl hr)),add_sub_cancel_left]

theorem primitive_continuous [NullSingletonClass μ] (hg : ∀ T : ℝ, 0 ≤ T → IntegrableOn g (Ioc 0 T) μ) :
    Continuous (primitive μ g) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max t 0 + 1
  have ht : t < T := (le_max_left t 0).trans_lt (lt_add_one _)
  have hT : 0 < T := (le_max_right t 0).trans_lt (lt_add_one _)
  have hc : ContinuousOn (primitive μ g) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive ((hg T hT.le).congr_set_ae Ioc_ae_eq_Icc.symm)
  have he (s : ℝ) : primitive μ g (max s 0) = primitive μ g s := by
    rcases le_total 0 s with h|h
    · rw [max_eq_left h]
    simp [primitive,Ioc_eq_empty_of_le h,max_eq_right h]
  have hlim := (hc (max t 0) ⟨le_max_right _ _,max_le ht.le hT.le⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.max (continuous_const (y := (0:ℝ)))).tendsto t,by
        filter_upwards [gt_mem_nhds ht] with s hs
        exact ⟨le_max_right _ _,max_le (le_of_lt hs) hT.le⟩⟩)
  simp only [comp_def,id_eq,he] at hlim
  exact hlim

theorem density_limit (hT : 0 < T) (hg : IntegrableOn g (Ioc 0 T) μ)
    {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {K : ℝ}
    (hb : ∀ l ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ‖F l r‖ ≤ K)
    (hl : ∀ᵐ s ∂(μ.restrict (Ioc 0 T)), ∀ l r : ℕ → ℝ,
      Tendsto l atTop (𝓝[<] s) → Tendsto r atTop (𝓝[≥] s) →
      Tendsto (fun n => F (l n) (r n)) atTop (𝓝 (G s))) :
    Tendsto (cells T (fun l r => F l r * (primitive μ g r - primitive μ g l))) atTop
      (𝓝 (∫ s in Ioc 0 T, G s * g s ∂μ)) := by
  let f := hg.aestronglyMeasurable.mk g
  have hm : Measurable f := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[μ.restrict (Ioc 0 T)] f := hg.aestronglyMeasurable.ae_eq_mk
  have hi : IntegrableOn f (Ioc 0 T) μ := hg.congr he
  have h := grid_cell_integrals_tendsto (τ := id) measurable_id hT
    (F := fun l r s => F l r * f s) (g := fun s => G s * f s)
    (w := fun s => K * ‖f s‖) (hi.norm.const_mul K) (fun _ _ => measurable_const.mul hm)
    (fun l hl r hr s _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb l hl r hr) (norm_nonneg _))
    (hl.mono fun s hs l r hl hr _ _ => (hs l r hl hr).mul_const (f s))
  have he' : (∫ s in Ioc 0 T, G s * g s ∂μ) = ∫ s in Ioc 0 T, G s * f s ∂μ :=
    integral_congr_ae (he.mono fun _ hs => congrArg (_ * ·) hs)
  rw [he']
  apply h.congr
  intro n
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := Finset.mem_range.mp hi
  have ha := (itoNode_mem hT hle.le).1
  have hz := (itoNode_mem hT hle).2
  dsimp only
  rw [primitive_diff hg ha ((itoNode_mono hT n) i.lt_succ_self).le hz,integral_const_mul]
  exact congrArg (_ * ·) (integral_congr_ae
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hz) le_rfl) he.symm))

end LevyIntegration.Exponential
