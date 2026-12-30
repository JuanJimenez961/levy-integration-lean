module

public import LevyIntegration.Estimates.Comparison
public import LevyIntegration.Estimates.Localization
import all LevyIntegration.Variance.Covariance

@[expose] public section

/-! # Maximal moments controlled by the energy clock -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

open MaximalInequality
variable {F : ST d × Ω → ℝ≥0∞} {K : ℝ≥0∞} {p q : ℝ} {t : ℝ≥0}

open GaussianWhite
variable {B : ξ.MixedBasis} {W : ξ.GaussianWhite} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

theorem GaussianWhite.Integral.energy_eq (hi : W.Integral H I) :
    (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) = fieldEnergy H P := by
  have := ξ.isProbability
  rw [fieldEnergy_prod hi.1.measurable]
  have hx := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    hi.memLp.aestronglyMeasurable
  have hy := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    (μ := (base d).prod P) hi.1.measurable.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat,NNReal.coe_ofNat] at hx hy
  rw [← hx,← hy,hi.isometry]

theorem MixedBasis.IsIntegral.energy_eq (hi : B.IsIntegral H I) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) :
    (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) = ENNReal.ofReal B.varianceRate * fieldEnergy H P := by
  have := ξ.isProbability
  have h := hi.second_moment hw he
  have hf := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
    (hi.memLp hw he).eLpNorm_lt_top
  rw [ENNReal.toReal_ofNat] at hf
  rw [integral_square hi.aemeasurable,integral_square hi.predictable.measurable.aemeasurable,
    ← fieldEnergy_prod hi.predictable.measurable] at h
  simpa only [ENNReal.ofReal_toReal hf.ne,ENNReal.ofReal_mul B.varianceRate_nonneg,
    ENNReal.ofReal_toReal he] using congrArg ENNReal.ofReal h

omit m in
theorem energy_stopped (H : Field d Ω) (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathEnergy (upTo t (stopAt τ H)) ω = past (energyDensity H) (capTime t (τ ω)) ω := by
  rw [past_energy]
  simp only [pathEnergy,energyDensity,upTo_stopAt,capTime]

theorem energy_stopped_finite (ξ : Noise d P)
    (hb : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ ω, past (energyDensity H) (capTime t (τ ω)) ω ≤ c) :
    fieldEnergy (upTo t (stopAt τ H)) P ≠ ∞ := by
  have := ξ.isProbability
  obtain ⟨c,hc,h⟩ := hb
  change (∫⁻ ω, pathEnergy _ ω ∂P) ≠ ∞
  simp_rw [energy_stopped]
  exact ne_top_of_le_ne_top (by simpa using hc :
    (∫⁻ _ : Ω, c ∂P) ≠ ∞) (lintegral_mono h)

theorem GaussianWhite.IsProcess.stoppedMoment (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    ξ.StoppedMoment X t 2 (energyDensity H) 1 := by
  refine ⟨hx.adapted,energy_adapted hx.predictable,fun τ hτ hb => ?_⟩
  have he := energy_stopped_finite ξ hb
  have hi := (W.extension_iff ((hx.predictable.stopAt hτ).upTo t) he).mp
    ((hx.stopped hτ hr).value t).extension
  refine ⟨hi.memLp.aemeasurable,?_⟩
  simp_rw [← energy_stopped,one_mul]
  exact hi.energy_eq.le

theorem MixedBasis.IsProcess.stoppedMoment (hx : B.IsProcess H X) (hw : ξ.White)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    ξ.StoppedMoment X t 2 (energyDensity H) (ENNReal.ofReal B.varianceRate) := by
  refine ⟨hx.adapted,energy_adapted hx.predictable,fun τ hτ hb => ?_⟩
  have hi := (hx.stopped hτ hr).value t
  refine ⟨hi.aemeasurable,?_⟩
  simp_rw [← energy_stopped]
  exact (hi.energy_eq hw (energy_stopped_finite ξ hb)).le

theorem IsIntegralProcess.stoppedMoment (hx : ξ.IsIntegralProcess H X) (hw : ξ.White)
    (hp : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    ξ.StoppedMoment X t 2 (energyDensity H) ξ.variance := by
  refine ⟨hx.adapted hp,energy_adapted hp,fun τ hτ hb => ?_⟩
  have hi := hx.stopped hp hτ hr t
  have hu := (hp.stopAt hτ).upTo t
  refine ⟨hi.aemeasurable hu,?_⟩
  simp_rw [← energy_stopped]
  exact (hw.energy_eq hu (energy_stopped_finite ξ hb) hi).le

end LevyIntegration.Noise
