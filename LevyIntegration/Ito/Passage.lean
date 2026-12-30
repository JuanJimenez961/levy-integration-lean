module

public import LevyIntegration.Ito.Centered
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Limits of the time integral and the nonlinear jump sum

The jump bound is local in the state variable. Uniform path convergence
on compact time intervals supplies a common compact range for the tail.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration.Ito.WindowItoTest

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {M : ℝ≥0 → Ω → ℝ} {X : ℕ → ℝ≥0 → Ω → ℝ}
    {T : ℝ} (V : WindowItoTest T)

/-- Uniform in time, local in the two spatial endpoints. -/
def LocallyQuadratic : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc 0 T, ∀ x y : ℝ, ‖x‖ ≤ B → ‖y‖ ≤ B →
    ‖V.remainder s x (y - x)‖ ≤ C * (y - x) ^ 2

theorem time_limit (hx : ∀ n, Adapted ξ.F (X n))
    {ω : Ω} (hl : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun n => leftEval (X n) t ω) atTop (𝓝 (leftEval M t ω))) :
    Tendsto (fun n => ∫ s in Ioc 0 T, V.vs s (leftEval (X n) s.toNNReal ω)) atTop
      (𝓝 (∫ s in Ioc 0 T, V.vs s (leftEval M s.toNNReal ω))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => V.bound)
  · intro n
    have hp : Measurable (fun s : ℝ => (s.toNNReal,ω)) :=
      (show Measurable (fun s : ℝ => s.toNNReal) by fun_prop).prodMk measurable_const
    have hm := (Noise.leftEval_measurable (hx n)).comp hp
    have h := V.meas_vs.comp (measurable_id.prodMk hm)
    simp only [Function.comp_def,Function.uncurry,id_eq] at h
    exact h.aestronglyMeasurable
  · exact integrableOn_const (by simp)
  · exact fun n => (ae_restrict_mem measurableSet_Ioc).mono fun s hs => V.bound_vs s hs _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((V.cont_vs s hs).tendsto _).comp (hl _ (Real.toNNReal_pos.mpr hs.1))

omit m in
private theorem bound_on_path (hq : V.LocallyQuadratic) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (u : ℝ → ℝ),
      (∀ t : ℝ≥0, Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 (Y t ω - u t))) →
      (∀ t ≤ T.toNNReal, ‖Y t ω‖ ≤ B) →
      ∀ s : ℝ, ‖V.remainder s (leftEval Y s.toNNReal ω) (u s)‖ ≤ C * u s ^ 2 := by
  obtain ⟨C,hC,h⟩ := hq B
  refine ⟨C,hC,fun Y ω u hj hb s => ?_⟩
  by_cases hs : s ∈ Ioc 0 T
  · have ht := Real.toNNReal_pos.mpr hs.1
    have hle := Real.toNNReal_mono hs.2
    let _ : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have hl : ‖leftEval Y s.toNNReal ω‖ ≤ B := by
      rw [leftEval_eq_of_tendsto ht (hj _)]
      apply le_of_tendsto (hj s.toNNReal).norm
      filter_upwards [self_mem_nhdsWithin] with t hmem
      exact hb t ((show t < s.toNNReal from hmem).le.trans hle)
    have he : Y s.toNNReal ω - leftEval Y s.toNNReal ω = u s := by
      rw [leftEval_eq_of_tendsto ht (hj _), sub_sub_cancel, Real.coe_toNNReal _ hs.1.le]
    simpa only [he] using h s hs _ _ hl (hb _ hle)
  · rw [remainder, ite_eq_right hs, norm_zero]
    exact mul_nonneg hC (sq_nonneg _)

omit m in
theorem jump_limit (hq : V.LocallyQuadratic)
    {ω : Ω} {u : ℝ → ℝ} {k : ℕ → ℕ} (hk : StrictMono k)
    (hsq : Summable (fun s => u s ^ 2))
    (hc : IsCadlag (fun t => M t ω))
    (hj : ∀ t : ℝ≥0, Tendsto (fun s => M s ω) (𝓝[<] t) (𝓝 (M t ω - u t)))
    (hx : ∀ n, ∀ t : ℝ≥0, Tendsto (fun s => X n s ω) (𝓝[<] t)
      (𝓝 (X n t ω - above (k n) (u t))))
    (hu : TendstoUniformlyOn (fun n t => X n t ω) (fun t => M t ω) atTop (Iic T.toNNReal))
    (hl : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun n => leftEval (X n) t ω) atTop (𝓝 (leftEval M t ω))) :
    Summable (fun s : ℝ => V.remainder s (leftEval M s.toNNReal ω) (u s)) ∧
    Tendsto (fun n => ∑' s : ℝ, V.remainder s (leftEval (X n) s.toNNReal ω)
      (above (k n) (u s))) atTop
      (𝓝 (∑' s : ℝ, V.remainder s (leftEval M s.toNNReal ω) (u s))) := by
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := 0) (b := T.toNNReal))).exists_norm_le
  have hb (t) (ht : t ≤ T.toNNReal) : ‖M t ω‖ ≤ B :=
    hB _ ⟨t,⟨bot_le,ht⟩,rfl⟩
  obtain ⟨C,hC,h⟩ := V.bound_on_path hq (B+1)
  refine ⟨Summable.of_norm_bounded (hsq.mul_left C)
    (h M ω u hj (fun t ht => (hb t ht).trans (by linarith))), ?_⟩
  apply tendsto_tsum_of_dominated_convergence (hsq.mul_left C)
  · intro s
    by_cases hs : s ∈ Ioc 0 T
    · have ht : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
      have hv (x) := (V.deriv_x s ht x).continuousAt.tendsto
      have hy := hl _ (Real.toNNReal_pos.mpr hs.1)
      have ha : Tendsto (fun n => above (k n) (u s)) atTop (𝓝 (u s)) :=
        tendsto_const_nhds.congr' ((hk.tendsto_atTop.eventually
          (eventually_above (u s))).mono fun _ he => he.symm)
      simp only [remainder, ite_eq_left hs]
      exact (((hv _).comp (hy.add ha)).sub ((hv _).comp hy)).sub
        ((((V.continuous_vx ht).tendsto _).comp hy).mul ha)
    · simp only [remainder, ite_eq_right hs]
      exact tendsto_const_nhds
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn
    have hb' (t) (ht : t ≤ T.toNNReal) : ‖X n t ω‖ ≤ B + 1 := by
      have he := hn t ht
      rw [dist_comm, dist_eq_norm] at he
      exact (norm_le_norm_sub_add (X n t ω) (M t ω)).trans (by linarith [hb t ht])
    intro s
    refine (h (X n) ω (fun r => above (k n) (u r)) (hx n) hb' s).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    unfold above
    split <;> simp [sq_nonneg]

end LevyIntegration.Ito.WindowItoTest
