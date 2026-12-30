module

public import LevyIntegration.Inhomogeneous.Maximal

@[expose] public section

/-! # Almost sure convergence of an independent series converging in probability -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.IndependentSeries

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {n k : ℕ} {ε : ℝ}

variable [IsFiniteMeasure P]

theorem eventually_close (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (ht : TendstoInMeasure P (partialSum X) atTop Y) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, dist (partialSum X k ω) (Y ω) < 3 * ε := by
  have h : Tendsto (fun k => P (errorSet X Y ε k)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp ht ε hε
  have h' := h.add (ENNReal.Tendsto.const_mul (a := 2) h (.inr (by norm_num)))
  rw [mul_zero,add_zero] at h'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1 / 2)))
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto h' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans (measure_mono (t := errorSet X Y ε n ∪ ⋃ j, excursions X ε n j) ?_)
    ((measure_union_le _ _).trans
      (add_le_add_right (maximal hm hi ht (fun k hk => (hN k (hn.trans hk)).le)) _))
  intro ω hω
  by_contra hh
  rw [mem_union,mem_iUnion,not_or,not_exists] at hh
  apply hω
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hx : ¬ ε ≤ dist (partialSum X n ω) (Y ω) := hh.1
  have hy : ¬ 2 * ε ≤ dist (partialSum X (n+j) ω) (partialSum X n ω) := hh.2 j
  linarith [dist_triangle (partialSum X (n+j) ω) (partialSum X n ω) (Y ω)]

/-- The almost sure assertion refers to the specified order of summation. -/
theorem tendsto_ae (hm : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P)
    (ht : TendstoInMeasure P (fun n => ∑ i ∈ Finset.range n, X i) atTop Y) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 (Y ω)) := by
  let Z := fun i => (hm i).mk (X i)
  have he : ∀ i, X i =ᵐ[P] Z i := fun i => (hm i).ae_eq_mk
  have hh : ∀ᵐ ω ∂P, ∀ i, X i ω = Z i ω := ae_all_iff.mpr he
  have ht' : TendstoInMeasure P (partialSum Z) atTop Y := by
    refine ht.congr (fun n => ?_) EventuallyEq.rfl
    filter_upwards [hh] with ω hw
    simp only [Finset.sum_apply,partialSum,hw]
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ k in atTop,
      dist (partialSum Z k ω) (Y ω) < 3 * (1 / ((j:ℝ)+1)) :=
    ae_all_iff.mpr fun _ => eventually_close (fun i => (hm i).measurable_mk)
      (hi.congr he) ht' (by positivity)
  filter_upwards [hh,hall] with ω hw hω
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/3))).exists
  filter_upwards [hω j] with k hk
  simp only [hw]
  exact hk.trans (by linarith)

end LevyIntegration.IndependentSeries
