module

public import LevyIntegration.Fubini.Poisson

@[expose] public section

/-! # Orthogonality is closed in L² -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

theorem finite_to_mark_memLp (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    MemLp (uncurry R) 2 (P.prod ξ.intensity) := by
  rw [memLp_iff]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hp.measurable.aestronglyMeasurable,ENNReal.toReal_ofNat,
    lintegral_prod _ (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable]
  exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)

theorem CompensatedL2.isometry (hi : ξ.CompensatedL2 R I) (hp : ξ.RealPredictable R)
    (hf : MemLp (uncurry R) 2 (P.prod ξ.intensity)) :
    eLpNorm I 2 P = eLpNorm (uncurry R) 2 (P.prod ξ.intensity) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hi.memLp_two.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hp.measurable.aestronglyMeasurable,
    ENNReal.toReal_ofNat,lintegral_prod _ (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable,
    hi.energy_eq hp (hp.square_finite hf)]
  rfl

theorem cut_limit {U : ℕ → Ω → ℝ} (hi : MemLp I 2 P) (hu : ∀ n, MemLp (U n) 2 P)
    (hc : ∀ n ω, U n ω = 0 ∨ U n ω = I ω) (hl : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, U n ω = I ω) :
    Tendsto (fun n => eLpNorm (U n - I) 2 P) atTop (𝓝 0) := by
  have hf := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
    hi.eLpNorm_lt_top
  rw [ENNReal.toReal_ofNat] at hf
  have h : Tendsto (fun n => ∫⁻ ω, ‖(U n - I) ω‖ₑ ^ (2:ℝ) ∂P) atTop
      (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun ω => ‖I ω‖ₑ ^ (2:ℝ))
      (fun n => ((hu n).sub hi).aestronglyMeasurable.aemeasurable.eNorm.pow_const _)
      (fun n => ae_of_all _ fun ω => ?_) hf.ne ?_
    · rcases hc n ω with he|he <;> simp [he]
    filter_upwards [hl] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    simp [hn]
  rw [lintegral_zero] at h
  simp_rw [fun n => eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num) ((hu n).sub hi).aestronglyMeasurable,ENNReal.toReal_ofNat]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using
    h.ennrpow_const (1/2:ℝ)

private theorem limit_L2 {U : ℕ → Ω → ℝ} (hi : MemLp I 2 P) (hu : ∀ n, MemLp (U n) 2 P)
    (hl : Tendsto (fun n => eLpNorm (U n - I) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => (hu n).toLp _) atTop (𝓝 (hi.toLp _)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply hl.congr'
  exact Eventually.of_forall fun n => eLpNorm_congr_ae
    ((hu n).coeFn_toLp.sub hi.coeFn_toLp).symm

theorem orthogonal_limit {U V : ℕ → Ω → ℝ} (hi : MemLp I 2 P) (hj : MemLp J 2 P)
    (hu : ∀ n, MemLp (U n) 2 P) (hv : ∀ n, MemLp (V n) 2 P)
    (hl : Tendsto (fun n => eLpNorm (U n - I) 2 P) atTop (𝓝 0))
    (hk : Tendsto (fun n => eLpNorm (V n - J) 2 P) atTop (𝓝 0))
    (h : ∀ n, (∫ ω, U n ω * V n ω ∂P) = 0) : (∫ ω, I ω * J ω ∂P) = 0 := by
  have he := (limit_L2 hi hu hl).inner (𝕜 := ℝ) (limit_L2 hj hv hk)
  simp only [L2.inner_def,Real.inner_apply] at he
  refine (integral_congr_ae (hi.coeFn_toLp.mul hj.coeFn_toLp)).symm.trans ?_
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => ((integral_congr_ae
    ((hu n).coeFn_toLp.mul (hv n).coeFn_toLp)).trans (h n)).symm

end LevyIntegration.Noise
