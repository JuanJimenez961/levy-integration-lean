module

public import LevyIntegration.DoleansDade.Process

@[expose] public section

/-! # Simultaneous log–Poisson representation with a first moment -/

open MeasureTheory Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

/-- Every right-continuous version agrees with the raw difference at all
times when the two absolutely convergent terms exist. -/
theorem RealPredictable.centered_all_times (hR : ξ.RealPredictable R)
    (h₁ : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = ξ.centered (Noise.markUpTo t R) ω := by
  have he (t : ℝ≥0) : M t =ᵐ[P] ξ.centered (Noise.markUpTo t R) := by
    apply (hM t).eq_centered (hR.markUpTo t)
    refine ne_top_of_le_ne_top h₁ (lintegral_mono fun ω => lintegral_mono fun a => ?_)
    classical
    unfold Noise.markUpTo
    rw [indicator_apply]
    split <;> simp
  filter_upwards [hr,hR.integrable_path h₁,hR.integrable_sample h₁,
    ae_all_iff.mpr fun j => he (denseSeq ℝ≥0 j)] with ω hω hi hs hd
  intro t
  apply tendsto_nhds_unique_of_frequently_eq (hω t).tendsto
    ((centered_right hi hs t).mono Ioi_subset_Ici_self).tendsto
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨s,hs',hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs')
  exact ⟨_, hsub hj, hd j⟩

/-- The log representation for random predictable marks. The exceptional
set is independent of the observation time. -/
theorem RealPredictable.doleansDade_log_process (hR : ξ.RealPredictable R)
    (hn : ∀ ω a, 0 ≤ R ω a)
    (h₁ : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω) ∧ Integrable (R ω) ξ.intensity ∧
      Integrable (fun a => log (1 + R ω a)) (ξ.N ω) ∧
      ∀ t, ξ.ddProcess R M t ω =
        exp (rawPath (ξ.N ω) (fun a => log (1 + R ω a)) t - rawPath ξ.intensity (R ω) t) := by
  filter_upwards [hR.centered_all_times h₁ hM hr,hR.integrable_sample h₁,hR.integrable_path h₁]
    with ω he hs hi
  have hl : Integrable (fun a => log (1 + R ω a)) (ξ.N ω) := by
    refine hs.mono' (measurable_const.add (hR.path ω)).log.aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith [hn ω a]))]
    exact sub_nonneg.mp (logGap_nonneg (hn ω a))
  refine ⟨hs, hi, hl, fun t => ?_⟩
  rw [ddProcess, he, centered, Noise.markUpTo,
    integral_indicator (measurable_markTime measurableSet_Ioc),
    integral_indicator (measurable_markTime measurableSet_Ioc)]
  unfold ddClock rawPath logGap
  rw [integral_sub hs.integrableOn hl.integrableOn]
  congr 1
  ring

end LevyIntegration.Noise
