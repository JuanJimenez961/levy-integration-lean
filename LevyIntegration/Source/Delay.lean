module

public import LevyIntegration.Source.Past
public import LevyIntegration.Gaussian.Construction

@[expose] public section

/-! # Approximation by strictly later Gaussian tests -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace LevyIntegration.Source.Gaussian

variable {d : ℕ} {s t : ℝ≥0}

open Noise.GaussianData

def later (t : ℝ≥0) (x : Test d) : Test d :=
  mask (base d) (S := {y | (t:ℝ) < y.1}) (measurableSet_lt measurable_const measurable_fst) x

theorem later_ae (t : ℝ≥0) (x : Test d) :
    later t x =ᵐ[base d] {y : ST d | (t:ℝ) < y.1}.indicator (⇑x) :=
  mask_apply _ (measurableSet_lt measurable_const measurable_fst) _

theorem later_support (t : ℝ≥0) (x : Test d) :
    ∀ᵐ y ∂base d, y.1 ≤ (t:ℝ) → later t x y = 0 := by
  filter_upwards [later_ae t x] with y hy
  intro h
  rw [hy]
  exact indicator_of_notMem (not_lt.mpr h) _

theorem later_tendsto {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 s)) (x : Test d)
    (hx : ∀ᵐ y ∂base d, y.1 ≤ (s:ℝ) → x y = 0) :
    Tendsto (fun n => later (u n) x) atTop (𝓝 x) := by
  let F n (y : ST d) := ((later (u n) x - x : Test d) y) ^ 2
  have he n : ∀ᵐ y ∂base d,
      F n y = if (u n : ℝ) < y.1 then 0 else (x y)^2 := by
    filter_upwards [Lp.coeFn_sub (later (u n) x) x,later_ae (u n) x] with y hy hy'
    simp only [F,hy,Pi.sub_apply,hy',indicator,mem_ofPred_eq]
    split <;> simp
  have h : Tendsto (fun n => ∫ y, F n y ∂base d) atTop (𝓝 (∫ _ : ST d, (0:ℝ) ∂base d)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => x y ^ 2)
      (fun n => (Lp.memLp (later (u n) x - x)).integrable_sq.aestronglyMeasurable)
      (Lp.memLp x).integrable_sq ?_ ?_
    · intro n
      filter_upwards [he n] with y hy
      rw [hy]
      split <;> simp [Real.norm_eq_abs,sq_nonneg]
    filter_upwards [ae_all_iff.mpr he,hx] with y hy hy'
    apply tendsto_const_nhds.congr'
    rcases le_or_gt y.1 (s:ℝ) with h|h
    · exact Eventually.of_forall fun n => by simp [hy n,hy' h]
    filter_upwards [(NNReal.continuous_coe.continuousAt.tendsto.comp hu).eventually
      (gt_mem_nhds h)] with n hn
    rw [hy,ite_eq_left (show (u n : ℝ) < y.1 from hn)]
  have hv n : (∫ y, F n y ∂base d) = ‖later (u n) x - x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [F,Real.inner_apply,sq]
  simp_rw [hv,integral_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

end LevyIntegration.Source.Gaussian
