module

public import LevyIntegration.Ito.CovariationStep
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # From interval limits to càdlàg weights for quadratic sums -/

open MeasureTheory Set Filter Function Metric
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {T : ℝ} {p : ℕ → ℕ → ℝ} {μ : Measure ℝ} {d : ℝ → ℝ} {j : Ioc 0 T → ℝ} {k : ℕ → ℕ}

def taggedSum (T : ℝ) (p : ℕ → ℕ → ℝ) (v : ℝ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), v (itoNode T n k) * p n k

/-- Convergence of raw sums on subintervals. The grid test uses [a,b)
because the tag precedes the increment. The limiting measure uses (a,b]. -/
def IntervalLimitsAlong (T : ℝ) (p : ℕ → ℕ → ℝ) (μ : Measure ℝ) (d : ℝ → ℝ)
    (j : Ioc 0 T → ℝ) (k : ℕ → ℕ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
    Tendsto (taggedSum T p ((Ico a b).indicator (fun _ => 1)) ∘ k) atTop
      (𝓝 ((∫ t in Ioc a b, d t ∂μ) + ∑' s : Ioc 0 T, (Ioc a b).indicator (fun _ => j s) s))

/-- The full sequence of partitions. -/
def IntervalLimits (T : ℝ) (p : ℕ → ℕ → ℝ) (μ : Measure ℝ) (d : ℝ → ℝ)
    (j : Ioc 0 T → ℝ) : Prop := IntervalLimitsAlong T p μ d j id

theorem IntervalLimits.along (h : IntervalLimits T p μ d j) (hk : StrictMono k) :
    IntervalLimitsAlong T p μ d j k :=
  fun a b ha hab hb => (h a b ha hab hb).comp hk.tendsto_atTop

private theorem IntervalLimitsAlong.step (h : IntervalLimitsAlong T p μ d j k)
    (hd : IntegrableOn d (Ioc 0 T) μ) (hj : Summable j)
    {v w : ℝ → ℝ} (hs : StepPair T v w) :
    IntegrableOn (fun s => w s * d s) (Ioc 0 T) μ ∧
    Summable (fun s : Ioc 0 T => w s * j s) ∧
    Tendsto (taggedSum T p v ∘ k) atTop
      (𝓝 ((∫ s in Ioc 0 T, w s * d s ∂μ) + ∑' s : Ioc 0 T, w s * j s)) := by
  induction hs with
  | zero =>
    simp only [zero_mul,integrableOn_zero,summable_zero,integral_zero,tsum_zero,add_zero,
      true_and]
    have he : taggedSum T p (fun _ => 0) = fun _ => 0 := by funext n; simp [taggedSum]
    rw [he]
    exact tendsto_const_nhds
  | @add v w _ a b ha hab hb c ih =>
    obtain ⟨hi,hs,ht⟩ := ih
    have hm : MeasurableSet (Ioc a b) := measurableSet_Ioc
    have hsub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha hb
    have h₁ : (fun s : ℝ => (w s + (Ioc a b).indicator (fun _ => c) s) * d s) =
        (fun s => w s * d s + c * (Ioc a b).indicator d s) := by
      funext s
      by_cases hmem : s ∈ Ioc a b <;> simp [hmem,add_mul]
    let D : Set (Ioc 0 T) := Subtype.val ⁻¹' Ioc a b
    have h₂ : (fun s : Ioc 0 T => (w s + (Ioc a b).indicator (fun _ => c) s) * j s) =
        (fun s : Ioc 0 T => w s * j s + c * D.indicator j s) := by
      funext s
      by_cases hmem : (s:ℝ) ∈ Ioc a b <;> simp [D,hmem,add_mul]
    have h₃ : (fun s : Ioc 0 T => (Ioc a b).indicator (fun _ => j s) s) = D.indicator j := by
      funext s
      by_cases hmem : (s:ℝ) ∈ Ioc a b <;> simp [D,hmem]
    have hi' := (hd.indicator hm).const_mul c
    have hs' := (hj.indicator D).mul_left c
    have hh := h a b ha hab hb
    rw [h₃] at hh
    rw [h₁,h₂]
    refine ⟨hi.add hi',hs.add hs',?_⟩
    rw [integral_add hi hi',integral_const_mul,integral_indicator hm,
      Measure.restrict_restrict hm,inter_eq_left.mpr hsub,hs.tsum_add hs',tsum_mul_left]
    have he : (∫ s in Ioc 0 T, w s * d s ∂μ) + c * (∫ s in Ioc a b, d s ∂μ) +
        ((∑' s : Ioc 0 T, w s * j s) + c * ∑' s, D.indicator j s) =
        ((∫ s in Ioc 0 T, w s * d s ∂μ) + ∑' s : Ioc 0 T, w s * j s) +
        c * ((∫ s in Ioc a b, d s ∂μ) + ∑' s, D.indicator j s) := by ring
    rw [he]
    apply (ht.add (hh.const_mul c)).congr
    intro n
    simp only [comp_apply, taggedSum]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : itoNode T (k n) i ∈ Ico a b <;> simp [he,add_mul]


private theorem taggedSum_dist (hT : 0 < T) {ε K : ℝ} (hε : 0 ≤ ε)
    {u v : ℝ → ℝ} (hv : ∀ s ∈ Ico 0 T, ‖u s - v s‖ ≤ ε)
    (n : ℕ) (hp : ∑ i ∈ Finset.range (n+1), ‖p n i‖ ≤ K) :
    dist (taggedSum T p u n) (taggedSum T p v n) ≤ ε * K := by
  rw [dist_eq_norm,taggedSum,taggedSum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp hε))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hlt := Finset.mem_range.mp hk
  have hm : itoNode T n k ∈ Ico 0 T := ⟨(itoNode_mem hT hlt.le).1,by
    simpa using (itoNode_mono hT n) hlt⟩
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hv _ hm) (norm_nonneg _)

/-- Uniform variation bounds turn ordinary interval limits into weighted
limits. The continuous integral and the sum both use the left limits of u. -/
theorem IntervalLimitsAlong.weighted (h : IntervalLimitsAlong T p μ d j k)
    (hT : 0 < T) (hd : IntegrableOn d (Ioc 0 T) μ) (hj : Summable j)
    {K : ℝ} (hp : ∀ n, ∑ i ∈ Finset.range (k n+1), ‖p (k n) i‖ ≤ K)
    {u : ℝ → ℝ} (hu : IsCadlag u) :
    IntegrableOn (fun s => leftLim u s * d s) (Ioc 0 T) μ ∧
    Tendsto (taggedSum T p u ∘ k) atTop
      (𝓝 ((∫ s in Ioc 0 T, leftLim u s * d s ∂μ) +
        ∑' s : Ioc 0 T, leftLim u s * j s)) := by
  let η := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hη (n) : 0 < η n := by unfold η; positivity
  have hη' : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v w hs hv hw using fun n => approx_steps hT hu (hη n)
  have hx n := h.step hd hj (hs n)
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hu
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  have hb (s) (hs : s ∈ Ioc 0 T) : ‖leftLim u s‖ ≤ B := by
    apply le_of_tendsto (hu.tendsto_nhdsLT_leftLim s).norm
    filter_upwards [Ioo_mem_nhdsLT hs.1] with t ht
    exact hB _ ⟨t,⟨ht.1.le,ht.2.le.trans hs.2⟩,rfl⟩
  have hbw (n s) (hs : s ∈ Ioc 0 T) : ‖w n s‖ ≤ B+1 := by
    have hη₁ : η n ≤ 1 := (div_le_self zero_le_one (le_add_of_nonneg_left (by positivity)))
    refine (norm_le_norm_sub_add (w n s) (leftLim u s)).trans ?_
    rw [norm_sub_rev]
    exact (add_le_add ((hw n s hs).trans hη₁) (hb s hs)).trans_eq (add_comm _ _)
  have hl (s) (hs : s ∈ Ioc 0 T) : Tendsto (fun n => w n s) atTop (𝓝 (leftLim u s)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hη'.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm,dist_eq_norm]
    exact (hw n s hs).trans_lt hn
  have ha : ∀ᵐ s ∂μ.restrict (Ioc 0 T),
      Tendsto (fun n => w n s * d s) atTop (𝓝 (leftLim u s * d s)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hl s hs).mul_const _
  have hm n := (hx n).1.aestronglyMeasurable
  have hi : Integrable (fun s => (B+1) * ‖d s‖) (μ.restrict (Ioc 0 T)) :=
    hd.norm.const_mul _
  have hlim := tendsto_integral_of_dominated_convergence _ hm hi (fun n =>
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbw n s hs) (norm_nonneg _)) ha
  have hts : Tendsto (fun n => ∑' s : Ioc 0 T, w n s * j s) atTop
      (𝓝 (∑' s : Ioc 0 T, leftLim u s * j s)) := by
    refine tendsto_tsum_of_dominated_convergence (hj.norm.mul_left (B+1))
      (fun s => (hl s s.property).mul_const _) (Eventually.of_forall fun n s => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbw n s s.property) (norm_nonneg _)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ha) ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb s hs).trans (by linarith)) (norm_nonneg _)
  · have he : Tendsto (fun n => η n * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using hη'.mul_const K
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hε' : 0 < ε/3 := by positivity
    obtain ⟨m,hm₁,hm₂⟩ := ((he.eventually (gt_mem_nhds hε')).and
      (Metric.tendsto_nhds.mp (hlim.add hts) _ hε')).exists
    filter_upwards [Metric.tendsto_nhds.mp (hx m).2.2 _ hε'] with n hn
    refine (dist_triangle _ (taggedSum T p (v m) (k n)) _).trans_lt ?_
    have h₁ := (taggedSum_dist hT (hη m).le (hv m) (k n) (hp n)).trans_lt hm₁
    exact (add_lt_add h₁ ((dist_triangle _ _ _).trans_lt
      (add_lt_add hn hm₂))).trans_eq (by ring)

theorem IntervalLimits.weighted (h : IntervalLimits T p μ d j)
    (hT : 0 < T) (hd : IntegrableOn d (Ioc 0 T) μ) (hj : Summable j)
    {K : ℝ} (hp : ∀ n, ∑ k ∈ Finset.range (n+1), ‖p n k‖ ≤ K)
    {u : ℝ → ℝ} (hu : IsCadlag u) :
    IntegrableOn (fun s => leftLim u s * d s) (Ioc 0 T) μ ∧
    Tendsto (taggedSum T p u) atTop
      (𝓝 ((∫ s in Ioc 0 T, leftLim u s * d s ∂μ) +
        ∑' s : Ioc 0 T, leftLim u s * j s)) :=
  IntervalLimitsAlong.weighted (k := id) h hT hd hj hp hu

end LevyIntegration.Ito
