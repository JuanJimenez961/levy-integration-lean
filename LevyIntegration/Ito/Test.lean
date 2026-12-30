module

public import LevyIntegration.Ito.Grid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Adapted from StablePAM/ComparisonItoTest.lean.

 Regularity of a time-dependent test on a compact time interval, and its spatial secant. -/
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace LevyIntegration.Ito

/-- The deterministic test is absolutely continuous in time with a specified density, and
continuously differentiable in space on the time strip. -/
structure WindowItoTest (T : ℝ) where
  v : ℝ → ℝ → ℝ
  vx : ℝ → ℝ → ℝ
  vs : ℝ → ℝ → ℝ
  meas_v : Measurable (uncurry v)
  meas_vx : Measurable (uncurry vx)
  meas_vs : Measurable (uncurry vs)
  cont_vx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ)
  cont_vs : ∀ s ∈ Ioc 0 T, Continuous (vs s)
  deriv_x : ∀ s ∈ Icc 0 T, ∀ x, HasDerivAt (v s) (vx s x) x
  time_increment : ∀ l ∈ Icc 0 T, ∀ r ∈ Icc 0 T, l ≤ r → ∀ x,
    (∫ s in Ioc l r, vs s x) = v r x - v l x
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bound_vx : ∀ s ∈ Icc 0 T, ∀ x, ‖vx s x‖ ≤ bound
  bound_vs : ∀ s ∈ Ioc 0 T, ∀ x, ‖vs s x‖ ≤ bound

namespace WindowItoTest
variable {T : ℝ} (V : WindowItoTest T)

noncomputable def secant (s x y : ℝ) := ∫ q in Ioc (0 : ℝ) 1, V.vx s (x + q * (y-x))

theorem secant_self (s x : ℝ) : V.secant s x x = V.vx s x := by
  simp [secant]

theorem norm_secant {s : ℝ} (hs : s ∈ Icc 0 T) (x y : ℝ) : ‖V.secant s x y‖ ≤ V.bound := by
  have h := norm_setIntegral_le_of_norm_le_const (by simp : (volume : Measure ℝ) (Ioc 0 1) < ∞)
    (fun q _ => V.bound_vx s hs (x + q*(y-x)))
  simpa [secant] using h

theorem secant_mul_sub {s : ℝ} (hs : s ∈ Icc 0 T) (x y : ℝ) :
    V.secant s x y * (y-x) = V.v s y - V.v s x := by
  let f := fun q : ℝ => x + q*(y-x)
  have hf (q : ℝ) : HasDerivAt f (y-x) q := by
    simpa [f] using ((hasDerivAt_id q).mul_const (y-x)).const_add x
  have hx : Continuous (V.vx s) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (V.cont_vx (s,u) ⟨hs,trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,Eventually.of_forall fun _ => ⟨hs,trivial⟩⟩)
  have hd (q : ℝ) : HasDerivAt (fun u => V.v s (f u)) (V.vx s (f q) * (y-x)) q :=
    (V.deriv_x s hs (f q)).comp q (hf q)
  have hc : Continuous (fun q => V.vx s (f q) * (y-x)) :=
    (hx.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun q _ => hd q)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const] at he
  simpa only [secant,f,one_mul,zero_mul,add_zero,add_sub_cancel] using he

theorem tendsto_secant {s x y : ℝ} (hs : s ∈ Icc 0 T) {r X Y : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 s)) (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (hmem : ∀ n, r n ∈ Icc 0 T) :
    Tendsto (fun n => V.secant (r n) (X n) (Y n)) atTop (𝓝 (V.secant s x y)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  apply tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => V.bound)
  · intro n
    apply Measurable.aestronglyMeasurable
    exact V.meas_vx.comp (measurable_const.prodMk (measurable_const.add (measurable_id.mul measurable_const)))
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun q => V.bound_vx _ (hmem n) _
  · apply ae_of_all
    intro q
    exact (V.cont_vx (s,x+q*(y-x)) ⟨hs,trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr.prodMk_nhds (hx.add ((hy.sub hx).const_mul q)),
        Eventually.of_forall fun n => ⟨hmem n,trivial⟩⟩)

end WindowItoTest
end LevyIntegration.Ito
