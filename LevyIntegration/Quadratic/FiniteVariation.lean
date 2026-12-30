module

public import LevyIntegration.Quadratic.Cover

@[expose] public section

/-! # Adding finite-variation terms to a continuous path -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {T : ℝ} {X Y A B : ℝ → ℝ} {k : ℕ → ℕ}

/-- The bound on variation required here only involves uniform grids. -/
def GridBV (T : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n, ∑ i ∈ Finset.range (n+1), |delta T Y n i| ≤ K

def crossSum (T : ℝ) (X Y : ℝ → ℝ) (n r : ℕ) :=
  ∑ i ∈ Finset.range r, delta T X n i * delta T Y n i

theorem qsum_add (T : ℝ) (X Y : ℝ → ℝ) (n r : ℕ) :
    qsum T (X+Y) n r = qsum T X n r + qsum T Y n r + 2 * crossSum T X Y n r := by
  unfold qsum crossSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [delta,Pi.add_apply]
  ring

theorem GridBV.sub (hx : GridBV T X) (hy : GridBV T Y) : GridBV T (X-Y) := by
  obtain ⟨a,ha,h1⟩ := hx
  obtain ⟨b,hb,h2⟩ := hy
  refine ⟨a+b,add_pos ha hb,fun n => le_trans ?_ (add_le_add (h1 n) (h2 n))⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [delta,Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem GridBV.cross_zero (hy : GridBV T Y) (hT : 0 < T) (hx : ContinuousOn X (Icc 0 T))
    (hk : StrictMono k) {r : ℕ → ℕ} (hr : ∀ n, r n ≤ k n+1) :
    Tendsto (fun n => crossSum T X Y (k n) (r n)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := hy
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/2/K := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) _ he
  filter_upwards [hk.tendsto_atTop.eventually ((itoMesh_tendsto T).eventually_lt_const hδ)]
    with n hn
  rw [Real.dist_eq,sub_zero,crossSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (r n), ε/2/K * |delta T Y (k n) i| := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := (Finset.mem_range.mp hi).trans_le (hr n)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (abs_nonneg _)
      rw [delta,← Real.dist_eq]
      refine hd _ (itoNode_mem hT (show i+1 ≤ k n+1 from h)) _ (itoNode_mem hT h.le) ?_
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ((itoNode_mono hT (k n)) i.lt_succ_self)),
        itoNode_succ,add_sub_cancel_left]
      exact hn
    _ ≤ ε/2/K * K := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb (k n))) he.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hr n))
        (fun _ _ _ => abs_nonneg _)
    _ < ε := by rw [div_mul_cancel₀ _ hK.ne']; linarith

theorem prefixError_add (hT : 0 < T) (hk : StrictMono k) (hc : ContinuousOn X (Icc 0 T))
    (hy : GridBV T Y) (hx : Tendsto (prefixError T X A ∘ k) atTop (𝓝 0))
    (hv : Tendsto (prefixError T Y B ∘ k) atTop (𝓝 0)) :
    Tendsto (prefixError T (X+Y) (A+B) ∘ k) atTop (𝓝 0) := by
  apply prefixError_iff.mpr
  intro r hr
  have ht := (prefixError_iff.mp hx r hr).add (prefixError_iff.mp hv r hr)
  have hu := ht.add ((hy.cross_zero hT hc hk hr).const_mul 2)
  rw [zero_add,mul_zero,zero_add] at hu
  refine hu.congr' (Eventually.of_forall fun j => ?_)
  simp only [qsum_add,Pi.add_apply]
  ring

theorem GridBV.prefix_zero (hy : GridBV T Y) (hT : 0 < T) (hc : ContinuousOn Y (Icc 0 T))
    (hk : StrictMono k) : Tendsto (prefixError T Y 0 ∘ k) atTop (𝓝 0) := by
  apply prefixError_iff.mpr
  intro r hr
  simpa only [qsum,sq,crossSum,Pi.zero_apply,sub_zero] using hy.cross_zero hT hc hk hr

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u f : α → ℝ}

def cumulative (u : α → ℝ) (μ : Measure α) (f : α → ℝ) (t : ℝ) :=
  ∫ a in u ⁻¹' Ioc 0 t, f a ∂μ

theorem cumulative_delta (hu : Measurable u) (hf : Integrable f μ)
    (hT : 0 < T) (n i : ℕ) :
    delta T (cumulative u μ f) n i =
      ∫ a in u ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1)), f a ∂μ := by
  have ha : 0 ≤ itoNode T n i := by simpa using (itoNode_mono hT n).monotone (Nat.zero_le i)
  have hb := ((itoNode_mono hT n) i.lt_succ_self).le
  rw [delta,cumulative,cumulative,← timePrimitive_sub hu hf (ha.trans hb),
    ← timePrimitive_sub hu hf ha,sub_sub_sub_cancel_right,timePrimitive_sub hu hf hb]

theorem cumulative_gridBV (hu : Measurable u) (hf : Integrable f μ) (hT : 0 < T) :
    GridBV T (cumulative u μ f) := by
  refine ⟨(∫ a, ‖f a‖ ∂μ)+1,add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ => norm_nonneg _) zero_lt_one,fun n => ?_⟩
  let L := fun i => timePrimitive u μ (fun a => ‖f a‖) (itoNode T n i)
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (L (i+1)-L i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold L
      rw [cumulative_delta hu hf hT,timePrimitive_sub hu hf.norm
        ((itoNode_mono hT n) i.lt_succ_self).le,← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [Finset.sum_range_sub]
      refine (sub_le_self _ (integral_nonneg fun _ => norm_nonneg _)).trans ?_
      exact (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => norm_nonneg _) hf.norm).trans (le_add_of_nonneg_right zero_le_one)

theorem cumulative_continuous (hu : Measurable u) (hf : Integrable f μ)
    (hn : ∀ t, μ (u ⁻¹' {t}) = 0) : Continuous (cumulative u μ f) := by
  have hc : Continuous (timePrimitive u μ f) := by
    refine continuous_iff_continuousAt.mpr fun t => continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iio_iff_Iic.mp ?_,timePrimitive_right hu hf t⟩
    have he := timePrimitive_sub_prelimit hu hf t
    rw [Measure.restrict_eq_zero.mpr (hn t),integral_zero_measure,sub_eq_zero] at he
    change Tendsto (timePrimitive u μ f) (𝓝[<] t) (𝓝 (timePrimitive u μ f t))
    rw [he]
    exact timePrimitive_left hu hf t
  have he : cumulative u μ f = fun t => timePrimitive u μ f (max t 0) - timePrimitive u μ f 0 := by
    funext t
    rcases le_total 0 t with h|h
    · rw [max_eq_left h,timePrimitive_sub hu hf h]
      rfl
    · simp [cumulative,max_eq_right h,Ioc_eq_empty_of_le h]
  rw [he]
  exact (hc.comp (continuous_id.max continuous_const)).sub continuous_const

end LevyIntegration.Ito
