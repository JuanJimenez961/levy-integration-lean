module

public import LevyIntegration.Process.LeftLimit
public import LevyIntegration.Process.MarkedDominated

@[expose] public section

/-! # The predictable linear term in Itô's formula

The derivative is evaluated at the left limit. A common bound on the
derivative gives an L² envelope that also controls the truncation errors.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration.Ito.WindowItoTest

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ} {T : ℝ}
    (V : WindowItoTest T)

def weight (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Ioc 0 T then V.vx p.1 p.2 else 0

theorem measurable_weight : Measurable V.weight :=
  Measurable.ite (measurable_fst measurableSet_Ioc) V.meas_vx measurable_const

/-- Time-restricted linear term for an arbitrary predictable marked driver. -/
def linear (M : ℝ≥0 → Ω → ℝ) (R : MarkField d Ω) : MarkField d Ω :=
  fun ω a => V.weight (markTime a, Noise.leftMark d M ω a) * R ω a

theorem linear_predictable (ha : Adapted ξ.F M) (hR : ξ.RealPredictable R) :
    ξ.RealPredictable (V.linear M R) := by
  have ht := ξ.kernel_predictable measurable_markTime
  have hl := Noise.leftMark_predictable ha
  constructor
  · have h := (V.measurable_weight.comp
        (ht.measurable.prodMk hl.measurable)).mul hR.measurable
    simp only [Function.comp_def, Function.uncurry,Pi.mul_def] at h ⊢
    exact h
  · exact (V.measurable_weight.comp
      (ht.predictable.prodMk hl.predictable)).mul hR.predictable

omit m in
theorem linear_bound (M : ℝ≥0 → Ω → ℝ) (R : MarkField d Ω) (ω : Ω) (a : Mark d) :
    ‖V.linear M R ω a‖ₑ ≤ ENNReal.ofReal V.bound * ‖R ω a‖ₑ := by
  rw [linear, eNorm_mul]
  apply mul_le_mul' _ le_rfl
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold weight
  split
  · next h => exact V.bound_vx _ ⟨h.1.le,h.2⟩ _
  · rw [norm_zero]
    exact V.bound_nonneg

theorem linear_second (M : ℝ≥0 → Ω → ℝ)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    (∫⁻ ω, ∫⁻ a, ‖V.linear M R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ :=
  Noise.mark_moment_mono (by norm_num) ENNReal.ofReal_ne_top hf (V.linear_bound M R)

theorem continuous_vx {s : ℝ} (hs : s ∈ Icc 0 T) : Continuous (V.vx s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (V.cont_vx (s,x) ⟨hs,trivial⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      Eventually.of_forall fun _ => ⟨hs,trivial⟩⟩)

omit m in
theorem linear_tendsto {X : ℕ → ℝ≥0 → Ω → ℝ} {k : ℕ → ℕ} (hk : StrictMono k)
    {ω : Ω} (hl : ∀ s : ℝ≥0, 0 < s →
      Tendsto (fun n => leftEval (X n) s ω) atTop (𝓝 (leftEval M s ω))) (a : Mark d) :
    Tendsto (fun n => V.linear (X n) (retain R (k n)) ω a) atTop
      (𝓝 (V.linear M R ω a)) := by
  by_cases h : markTime a ∈ Ioc 0 T
  · simp only [linear,weight,ite_eq_left h,Noise.leftMark,retain]
    apply (((V.continuous_vx ⟨h.1.le,h.2⟩).tendsto _).comp
      (hl _ (Real.toNNReal_pos.mpr h.1))).mul
    apply tendsto_const_nhds.congr'
    filter_upwards [hk.tendsto_atTop.eventually (eventually_above (R ω a))] with i hi using hi.symm
  · simp only [linear,weight,ite_eq_right h,zero_mul]
    exact tendsto_const_nhds

/-- Convergence in probability of the linear terms. The proof uses
mean-square convergence and needs no first moment of the limiting field. -/
theorem linear_limit (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (ha : Adapted ξ.F M) {X : ℕ → ℝ≥0 → Ω → ℝ} (hx : ∀ n, Adapted ξ.F (X n))
    {k : ℕ → ℕ} (hk : StrictMono k) (hl : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s →
      Tendsto (fun n => leftEval (X n) s ω) atTop (𝓝 (leftEval M s ω)))
    {I : Ω → ℝ} (hi : ξ.CompensatedL2 (V.linear M R) I) :
    TendstoInMeasure P (fun n => ξ.centered (V.linear (X n) (retain R (k n)))) atTop I := by
  have hu n := V.linear_predictable (hx n) (hR.truncate (k n))
  have h1 n := Noise.mark_first_mono ENNReal.ofReal_ne_top
    (retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) (k n) hf)
    (V.linear_bound (X n) (retain R (k n)))
  have hb : ENNReal.ofReal V.bound + ENNReal.ofReal V.bound ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  apply measure_of_square_limit (fun n => ξ.centered_aemeasurable (hu n) (h1 n)) hi.1
  refine hi.dominated_limit (V.linear_predictable ha hR) hR hf hu h1 hb ?_ ?_
  · intro n ω a
    rw [add_mul]
    exact eNorm_sub_le.trans (add_le_add
      ((V.linear_bound _ _ _ _).trans (mul_le_mul' le_rfl (above_le _ _)))
      (V.linear_bound _ _ _ _))
  · exact hl.mono fun _ h => V.linear_tendsto hk h

end LevyIntegration.Ito.WindowItoTest
