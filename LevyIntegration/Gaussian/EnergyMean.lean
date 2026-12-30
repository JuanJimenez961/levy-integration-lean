module

public import LevyIntegration.Gaussian.Local

@[expose] public section

/-! # Gaussian Daniell continuity in capped path energy

Each dominated simple test has almost surely finite energy and may
be stopped at one. The bound therefore applies to arbitrary envelopes,
including ones with infinite energy on some paths.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

omit m in
theorem pathEnergy_mono (hb : ∀ z, |G z| ≤ |H z|) (ω : Ω) :
    pathEnergy G ω ≤ pathEnergy H ω := by
  refine lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hb _)

private theorem stopped_pathEnergy_le (hp : ξ.Predictable H) {ω : Ω}
    (hω : pathEnergy H ω ≠ ∞) :
    pathEnergy ((stopRegion H 1).indicator H) ω ≤ 2 * min 1 (pathEnergy H ω) := by
  by_cases he : pathEnergy H ω ≤ 1
  · rw [min_eq_right he,two_mul]
    refine le_trans (pathEnergy_mono (H := H) ?_ ω) le_self_add
    intro z
    by_cases hz : z ∈ stopRegion H 1 <;> simp [hz]
  rw [min_eq_left (le_of_not_ge he),mul_one]
  let B := {y | (y,ω) ∈ stopRegion H 1}
  have hm : MeasurableSet B := (predictable_stopRegion hp 1).measurable.preimage
    (measurable_id.prodMk measurable_const)
  have hs : B ⊆ {y | (y,ω) ∈ beforeLevel (energyDensity H) 2} := by
    intro y hy
    apply (throughLevel_iff_beforeLevel (A := energyDensity H) (ω := ω) hω 2 y).mp
    exact (show LevyIntegration.past (energyDensity H) y.1 ω ≤ (↑(1:ℕ):ℝ≥0∞) from hy).trans_lt
      (Nat.cast_lt.mpr (by decide : 1 < 2))
  have hb := stopped_mass_all (energyDensity H) 2 ω
  rw [Nat.cast_ofNat] at hb
  refine le_trans ?_ ((lintegral_mono_set hs).trans hb)
  rw [← lintegral_indicator hm]
  refine lintegral_mono fun y => ?_
  by_cases hy : (y,ω) ∈ stopRegion H 1
  · rw [indicator_of_mem (show y ∈ B from hy),energyDensity,indicator_of_mem hy]
    exact le_rfl
  · rw [indicator_of_notMem (show y ∉ B from hy),energyDensity,indicator_of_notMem hy]
    simp

private theorem stopped_norm_le (hs : ξ.SimpleField H) :
    eLpNorm ((stopRegion H 1).indicator H) 2 ((base d).prod P) ≤
      (2 * ∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ^ (1/2:ℝ) := by
  let _ := ξ.isProbability
  have hm := ((predictable_stopRegion hs.1 1).indicator hs.1).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat, ← fieldEnergy_prod hm]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top (measurable_pathEnergy hs.1) hs.finite_energy] with ω hω
  exact stopped_pathEnergy_le hs.1 hω.ne

/-- Quantitative upper bound in terms of expected capped path energy. -/
theorem mean_le_capped_pathEnergy (W : ξ.GaussianWhite) (H : Field d Ω) :
    W.rule.mean H ≤ (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) +
      (2 * ∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ^ (1/2:ℝ) := by
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun X => iSup_le fun hx => ?_
  have hle : (∫⁻ ω, min 1 (pathEnergy F ω) ∂P) ≤ ∫⁻ ω, min 1 (pathEnergy H ω) ∂P :=
    lintegral_mono fun ω => min_le_min le_rfl (pathEnergy_mono hb ω)
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min (measurable_pathEnergy hs.1)
  have h := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
  rw [one_mul] at h
  calc
    _ ≤ W.rule.mean F := le_iSup_of_le F (le_iSup_of_le hs (le_iSup_of_le (fun _ => le_rfl)
      (le_iSup_of_le X (le_iSup_of_le hx le_rfl))))
    _ ≤ _ := by
      refine (W.mean_le_stopped hs.1 1 F).trans (add_le_add ?_ ?_)
      · refine (measure_mono ?_).trans (h.trans hle)
        intro ω hω
        exact le_min le_rfl (by simpa using (show (↑(1:ℕ):ℝ≥0∞) < pathEnergy F ω from hω).le)
      · exact (stopped_norm_le hs).trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hle)
          (by norm_num))

theorem mean_tendsto_of_capped_pathEnergy (W : ξ.GaussianWhite) {H : ℕ → Field d Ω}
    (hl : Tendsto (fun n => ∫⁻ ω, min 1 (pathEnergy (H n) ω) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => W.rule.mean (H n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := 2) hl (.inr (by norm_num))
  have h' := hl.add (h.ennrpow_const (1/2:ℝ))
  rw [mul_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),zero_add] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le)
    (fun n => W.mean_le_capped_pathEnergy (H n))

end LevyIntegration.Noise.GaussianWhite
