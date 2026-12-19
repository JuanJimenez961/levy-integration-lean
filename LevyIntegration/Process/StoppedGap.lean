module

public import LevyIntegration.Process.Interval
public import LevyIntegration.Process.Tail

@[expose] public section

/-!
# A cutoff error bound uniform in the stopping time

On each characteristic level the drift and large jumps cancel. Restriction
to any stochastic interval only reduces the squared error of the small jumps.
-/

open MeasureTheory Filter Set Classical
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω}

private theorem cutoff_gap_mono (H : Field d Ω) (ξ : Noise d P) (m i j : ℕ)
    (τ : Ω → WithTop ℝ≥0) :
    ξ.retainedGap (ξ.small (stopAt τ (ξ.stop H m)) m) i j ≤
      ξ.retainedGap (ξ.small H m) i j := by
  refine lintegral_mono fun ω => lintegral_mono fun a => ?_
  have h : ξ.small (stopAt τ (ξ.stop H m)) m ω a = 0 ∨
      ξ.small (stopAt τ (ξ.stop H m)) m ω a = ξ.small H m ω a := by
    unfold small jump
    generalize ξ.stop H m = V
    unfold stop
    rw [indicator_apply]
    split
    · unfold stopAt
      rw [indicator_apply]
      split
      · exact Or.inr rfl
      · simp [χ]
    · simp [χ]
  unfold retain
  rcases h with h | h
  · simp [h, above]
  · rw [h]

/-- The bound holds with the same right-hand side for every stopping time. -/
theorem cutoff_tail (hH : ξ.Predictable H) (ha : ξ.admissible H) (m i j : ℕ)
    {ε : ℝ} (he : 0 < ε) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ξ.F τ) :
    P {ω | ε < |ξ.approx (stopAt τ H) i ω - ξ.approx (stopAt τ H) j ω|} ≤
      P (ξ.levelEvent H m)ᶜ + ξ.retainedGap (ξ.small H m) i j / ENNReal.ofReal (ε^2) := by
  let K := stopAt τ (ξ.stop H m)
  have hk : ξ.Predictable K := (hH.beforeLevel hH ha m).stopAt hτ
  have haK : ξ.admissible K :=
    ξ.admissible_mono (ξ.admissible_mono ha (abs_indicator_le _ _)) (abs_indicator_le _ _)
  let R := ξ.small K m
  have hr := small_predictable hk haK m
  have hf := small_finite hk haK m
  have h1 := fun i => retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) i hf
  let X := fun ω => ξ.centered (retain R i) ω - ξ.centered (retain R j) ω
  have hm : AEMeasurable X P := (ξ.centered_aemeasurable (hr.truncate i) (h1 i)).sub
    (ξ.centered_aemeasurable (hr.truncate j) (h1 j))
  have htail : P {ω | ε < |X ω|} ≤
      ξ.retainedGap (ξ.small H m) i j / ENNReal.ofReal (ε^2) := by
    have h := meas_ge_le_lintegral_div (hm.eNorm.pow_const (2:ℝ))
      (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne' ENNReal.ofReal_ne_top
    refine le_trans (le_trans (measure_mono ?_) h)
      (ENNReal.div_le_div_right ((centered_difference_le (hr.truncate i) (hr.truncate j)
        (h1 i) (h1 j)).trans (cutoff_gap_mono H ξ m i j τ)) _)
    intro ω hw
    change ENNReal.ofReal (ε^2) ≤ ‖X ω‖ₑ ^ (2:ℝ)
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ he.le (le_of_lt hw) 2)
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl htail))
  have hs (r : ℕ) := (ae_restrict_iff' (levelEvent_meas hk m)).mp (approx_split hk haK m r)
  filter_upwards [hs i, hs j] with ω hi hj
  intro hw
  by_cases hω : ω ∈ ξ.levelEvent H m
  · have heq : ∀ y, stopAt τ H (y,ω) = K (y,ω) := by
      intro y
      have h : H (y,ω) = ξ.stop H m (y,ω) := stopped_eq_of_mass_lt (ξ := ξ) hω y
      simp only [K, stopAt, indicator_apply, h]
    have hω' : ω ∈ ξ.levelEvent K m := by
      refine lt_of_le_of_lt (lintegral_mono fun y => ?_) (show ξ.mass H ω < m from hω)
      rw [← heq y]
      unfold stopAt
      rw [indicator_apply]
      split
      · exact le_rfl
      · rw [ξ.characteristic_zero]; exact zero_le
    right
    change ε < |ξ.approx (stopAt τ H) i ω - ξ.approx (stopAt τ H) j ω| at hw
    rw [ξ.approx_eq_of_path_eq heq i, ξ.approx_eq_of_path_eq heq j, hi hω', hj hω',
      add_sub_add_left_eq_sub] at hw
    exact hw
  · exact Or.inl hω

end LevyIntegration.Noise
