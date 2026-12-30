module

public import LevyIntegration.DoleansDade.Approximation
public import LevyIntegration.Ito.Local
import all LevyIntegration.Ito.Local

@[expose] public section

/-! # The stochastic integral equation for the Doléans–Dade exponential -/

open MeasureTheory Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

private theorem ddGradient_limit (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    {k : ℕ → ℕ} (hk : StrictMono k) (ha : Adapted ξ.F M)
    (hl : ∀ᵐ ω ∂P, ∀ t, 0 < t →
      Tendsto (fun n => leftEval (ξ.ddRawLog (retain R (k n))) t ω) atTop
        (𝓝 (leftEval (ξ.ddLog R M) t ω)))
    {g : ℝ → ℝ} {B : ℝ} (hg : ContDiff ℝ 2 g) (hb : ∀ x, ‖deriv g x‖ ≤ B)
    {t : ℝ≥0} {I : Ω → ℝ}
    (hi : ξ.CompensatedL2 (markUpTo t (itoGradient g (ξ.ddLog R M) R)) I) :
    TendstoInMeasure P (fun n =>
      ξ.centered (markUpTo t (itoGradient g (ξ.ddRawLog (retain R (k n))) (retain R (k n)))))
      atTop I := by
  let V := scalarTest t hg hb
  have he (X : ℝ≥0 → Ω → ℝ) (Q : MarkField d Ω) :
      V.linear X Q = markUpTo t (itoGradient g X Q) := by
    funext ω a
    simp only [WindowItoTest.linear,WindowItoTest.weight,markUpTo,
      indicator,mem_preimage,itoGradient,V,scalarTest]
    split <;> simp
  have h1 n := retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) (k n) h2
  have hx (n) : Adapted ξ.F (ξ.ddRawLog (retain R (k n))) := by
    have hp := hR.truncate (k n)
    have hq : (∫⁻ ω, ∫⁻ a, ‖retain R (k n) ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top h2 (lintegral_mono fun ω => lintegral_mono fun a =>
        ENNReal.rpow_le_rpow (above_le _ _) (by norm_num))
    exact hp.ddLog_adapted (hp.centered_adapted (hp.integrable_sample (h1 n)))
      (hp.ddClock_integrable (retained_positive hn _) hq)
  rw [← he] at hi
  simpa only [he] using V.linear_limit hR h2
    (hR.ddLog_adapted ha (hR.ddClock_integrable hn h2)) hx hk hl hi

private theorem ddGradient_agreement (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    {k : ℕ → ℕ} (hk : StrictMono k) (ha : Adapted ξ.F M)
    (hl : ∀ᵐ ω ∂P, ∀ t, 0 < t →
      Tendsto (fun n => leftEval (ξ.ddRawLog (retain R (k n))) t ω) atTop
        (𝓝 (leftEval (ξ.ddLog R M) t ω)))
    (hx : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => ξ.ddRawLog (retain R (k n)) t ω)
      atTop (𝓝 (ξ.ddLog R M t ω)))
    {g : ℝ → ℝ} {A B : ℝ} (hg : ContDiff ℝ 2 g) (hb : ∀ x, ‖deriv g x‖ ≤ B)
    (he : ∀ x, ‖x‖ ≤ A → g x = exp x ∧ deriv g x = exp x)
    (t : ℝ≥0) {I : Ω → ℝ}
    (hi : ξ.CompensatedL2 (markUpTo t (itoGradient g (ξ.ddLog R M) R)) I) :
    ∀ᵐ ω ∂P, 0 < t → (∀ᶠ n in atTop, ∀ u ≤ t, ‖ξ.ddRawLog (retain R (k n)) u ω‖ ≤ A) →
      I ω = exp (ξ.ddLog R M t ω) - 1 := by
  obtain ⟨l,hl',hv⟩ := (ddGradient_limit hR hn h2 hk ha hl hg hb hi).exists_seq_tendsto_ae
  have h1 n := retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) (k n) h2
  filter_upwards [hx,hv,ξ.ae_simpleSample,ξ.positiveTimes,
    ae_all_iff.mpr fun n => (hR.truncate (k n)).integrable_sample (h1 n),
    ae_all_iff.mpr fun n => (hR.truncate (k n)).integrable_path (h1 n)] with ω h hω hs hz hr hj
  intro ht hu
  apply tendsto_nhds_unique_of_eventuallyEq hω (((h t).comp hl'.tendsto_atTop).rexp.sub_const 1)
  filter_upwards [hl'.tendsto_atTop.eventually hu] with i hi'
  exact ddRawLog_equation (retained_positive hn _ ω) ((hR.truncate _).path ω)
    hs hz (hj (l i)) (hr (l i)) ht hg hb he hi'

/-- The solution convention is Y = 1 + ∫ Y₋ R dÑ, with the local integral
defined by eventual agreement of L² processes on each bounded interval. -/
def SolvesDD (ξ : Noise d P) (R : MarkField d Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ξ.IsLocalMarkedIntegral (fun ω a => leftMark d Y ω a * R ω a) (fun t ω => Y t ω - 1)

set_option maxHeartbeats 600000 in
theorem RealPredictable.doleansDade_equation (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) :
    ξ.SolvesDD R (ξ.ddProcess R M) := by
  obtain ⟨k,hk,hp⟩ := hR.ddLog_approximation hn h2 hM hc
  let Z := ξ.ddLog R M
  let Y := ξ.ddProcess R M
  have haz := hR.ddLog_adapted ha (hR.ddClock_integrable hn h2)
  have hay : Adapted ξ.F Y := fun t => continuous_exp.measurable.comp (haz t)
  have hp' : ξ.RealPredictable (fun ω a => leftMark d Y ω a * R ω a) := by
    have h := leftMark_predictable (d := d) hay
    exact ⟨h.measurable.mul hR.measurable,h.predictable.mul hR.predictable⟩
  choose g B hg hb he using cutoff_exists (show ContDiff ℝ 2 exp from contDiff_exp)
  simp only [Real.deriv_exp] at he
  let U := fun j => Noise.itoGradient (g j) Z R
  have hu : ∀ j, ξ.RealPredictable (U j) := fun j => hR.itoGradient haz (hg j)
  have hq j := itoGradient_second Z h2 (hb j)
  choose I hi hai hci _ using fun j => (hu j).exists_marked_process (hq j)
  have hag j r := ddGradient_agreement hR hn h2 hk ha (hp.mono fun _ h => h.2.2.1)
    (hp.mono fun _ h => h.2.1) (hg j) (hb j) (he j) (denseSeq ℝ≥0 r) (hi j _)
  refine IsLocalMarkedIntegral.of_eventually hp' hu hq hi hai
    (fun j => (hci j).mono fun _ h => h.2.1) ?_
  filter_upwards [hp,ae_all_iff.mpr hci,ae_all_iff.mpr fun j => ae_all_iff.mpr (hag j)]
    with ω h hω hd
  intro b
  obtain ⟨A,hz,hx⟩ := h.2.2.2 (b+1)
  obtain ⟨N,hN⟩ := exists_nat_gt A
  filter_upwards [eventually_ge_atTop N] with j hj
  have hle := hN.le.trans (Nat.cast_le.mpr hj)
  constructor
  · intro a ha'
    have ht := Real.toNNReal_pos.mpr ha'.1
    have ht' := (Real.toNNReal_le_iff_le_coe.mpr ha'.2).trans (lt_add_one b).le
    have hl := h.1.tendsto_nhdsLT_leftLim (markTime a).toNNReal
    have hb' := (leftEval_bound hz ht ht' hl).trans hle
    exact congrArg (· * R ω a) ((he j _ hb').2.trans (by
      rw [leftEval_eq_of_tendsto (M := Z) ht hl]
      exact (leftEval_eq_of_tendsto (M := Y) ht hl.rexp).symm))
  · intro t ht
    apply tendsto_nhds_unique_of_frequently_eq ((hω j).2.1.isRightContinuous t).tendsto
      ((h.1.isRightContinuous t).tendsto.rexp.sub_const 1)
    apply frequently_iff.mpr
    intro S hS
    obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
    obtain ⟨_,⟨r,rfl⟩,hr⟩ := (denseRange_denseSeq ℝ≥0).exists_between
      (show t < min s (b+1) from lt_min hs (ht.trans_lt (lt_add_one _)))
    exact ⟨_,hsub ⟨hr.1,(lt_min_iff.mp hr.2).1⟩,hd j r (bot_le.trans_lt hr.1)
      (hx.mono fun _ h' u hu' => (h' u (hu'.trans (lt_min_iff.mp hr.2).2.le)).trans hle)⟩

end LevyIntegration.Noise
