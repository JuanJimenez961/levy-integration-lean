module

public import LevyIntegration.Quadratic.FiniteVariation
public import LevyIntegration.JumpTimes

@[expose] public section

/-! # Quadratic variation of an absolutely summable series of jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {d : ℕ} {μ : Measure (Mark d)} {f : Mark d → ℝ} {T : ℝ}

/-- The absolute integral bounds every increment of the primitive. -/
private theorem primitive_bound (hf : Integrable f μ) (s : ℝ) :
    ‖timePrimitive markTime μ f s‖ ≤ ∫ a, ‖f a‖ ∂μ :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) hf.norm)

private def cellDefect (μ : Measure (Mark d)) (f : Mark d → ℝ) (l r : ℝ) (a : Mark d) :=
  ‖(timePrimitive markTime μ f r - timePrimitive markTime μ f l) * f a - f a ^ 2‖

private theorem defect_limit (h : SimpleSample μ) (hm : Measurable f)
    (hf : Integrable f μ) (h2 : Integrable (fun a => f a ^ 2) μ) (hT : 0 < T) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1),
      ∫ a in markTime ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1)),
        cellDefect μ f (itoNode T n i) (itoNode T n (i+1)) a ∂μ)
      atTop (𝓝 0) := by
  let M := ∫ a, ‖f a‖ ∂μ
  let w := fun a => (M+M)*‖f a‖ + ‖f a ^ 2‖
  have hw : Integrable w μ := (hf.norm.const_mul _).add h2.norm
  rw [← integral_zero (μ := μ.restrict (markTime ⁻¹' Ioc 0 T)) (G := ℝ)]
  refine grid_cell_integrals_tendsto measurable_markTime hT (F := cellDefect μ f)
    hw.integrableOn ?_ ?_ ?_
  · intro l r
    unfold cellDefect
    fun_prop
  · intro l _ r _ a _
    rw [cellDefect,norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (primitive_bound hf r) (primitive_bound hf l)))
      (norm_nonneg _)
  filter_upwards [ae_restrict_of_ae h.carried] with a ha
  intro l r hl hr _ _
  have h1 := (timePrimitive_left measurable_markTime hf (markTime a)).comp hl
  have h2' := (timePrimitive_right measurable_markTime hf (markTime a)).tendsto.comp hr
  have he : timePrimitive markTime μ f (markTime a) - timePrelimit markTime μ f (markTime a)
      = f a := by
    rw [timePrimitive_sub_prelimit measurable_markTime hf]
    exact h.sliceValue_at f a ha
  have hl' := (((h2'.sub h1).mul_const (f a)).sub_const (f a ^ (2:ℕ))).norm
  rw [he,← sq,sub_self,norm_zero] at hl'
  exact hl'

private theorem cell_error (hf : Integrable f μ) (h2 : Integrable (fun a => f a ^ 2) μ)
    (hT : 0 < T) (n i : ℕ) :
    ‖delta T (cumulative markTime μ f) n i ^ 2 -
      delta T (cumulative markTime μ (fun a => f a ^ 2)) n i‖ ≤
      ∫ a in markTime ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1)),
        cellDefect μ f (itoNode T n i) (itoNode T n (i+1)) a ∂μ := by
  rw [cumulative_delta measurable_markTime hf hT, cumulative_delta measurable_markTime h2 hT]
  unfold cellDefect
  simp_rw [timePrimitive_sub measurable_markTime hf ((itoNode_mono hT n) i.lt_succ_self).le]
  rw [sq,← integral_const_mul,
    ← integral_sub (hf.integrableOn.const_mul _) h2.integrableOn]
  exact norm_integral_le_integral_norm _

/-- The largest prefix error vanishes. A jump precisely at a grid endpoint
is included in the cell ending at that endpoint. -/
theorem prefixError_atomic (h : SimpleSample μ) (hm : Measurable f)
    (hf : Integrable f μ) (h2 : Integrable (fun a => f a ^ 2) μ) (hT : 0 < T) :
    Tendsto (prefixError T (cumulative markTime μ f)
      (cumulative markTime μ (fun a => f a ^ 2))) atTop (𝓝 0) := by
  apply prefixError_iff.mpr
  intro r hr
  let A := cumulative markTime μ (fun a => f a ^ 2)
  have he (n) : A (itoNode T n (r n)) = ∑ i ∈ Finset.range (r n), delta T A n i := by
    unfold delta
    rw [Finset.sum_range_sub (fun i => A (itoNode T n i))]
    simp [A,cumulative]
  refine squeeze_zero_norm (fun n => ?_) (defect_limit h hm hf h2 hT)
  dsimp only [A] at he
  rw [qsum,he n,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => cell_error hf h2 hT n i)).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hr n))
    (fun _ _ _ => integral_nonneg fun _ => norm_nonneg _)

end LevyIntegration.Ito
