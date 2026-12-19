module

public import LevyIntegration.BasicTheory

@[expose] public section

/-! # Decomposition of a cutoff integral on a characteristic level -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}


namespace Noise

def mass (ξ : Noise d P) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d

def levelEvent (ξ : Noise d P) (H : Field d Ω) (m : ℕ) : Set Ω :=
  {ω | ξ.mass H ω < m}

theorem levelEvent_meas (hH : ξ.Predictable H) (m : ℕ) :
    MeasurableSet (ξ.levelEvent H m) :=
  measurableSet_lt (ξ.measurable_characteristic.comp hH.measurable).lintegral_prod_left'
    measurable_const

theorem levelEvent_cover (ha : ξ.admissible H) :
    ∀ᵐ ω ∂P, ∃ m, ω ∈ ξ.levelEvent H m :=
  ha.mono fun _ h => ENNReal.exists_nat_gt h

def stop (ξ : Noise d P) (H : Field d Ω) (m : ℕ) : Field d Ω :=
  (beforeLevel (ξ.characteristic ∘ H) m).indicator H

def small (ξ : Noise d P) (H : Field d Ω) (m : ℕ) : MarkField d Ω :=
  fun ω a => χ (jump (ξ.stop H m) ω a)

theorem small_predictable (hH : ξ.Predictable H) (ha : ξ.admissible H) (m : ℕ) :
    ξ.RealPredictable (ξ.small H m) :=
  (hH.beforeLevel hH ha m).jump.realtest measurable_χ

theorem small_finite (hH : ξ.Predictable H) (ha : ξ.admissible H) (m : ℕ) :
    (∫⁻ ω, ∫⁻ a, ‖ξ.small H m ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  let _ := ξ.sigmaFinite
  refine ne_top_of_le_ne_top (finite_stopped_characteristic hH m)
    (lintegral_mono fun ω => ?_)
  rw [intensity, lintegral_prod _ (((small_predictable hH ha m).path ω).eNorm.pow_const
    (2:ℝ)).aemeasurable]
  refine lintegral_mono fun y => le_trans ?_ le_add_self
  unfold scaledMoment
  refine lintegral_mono fun z => ENNReal.rpow_le_rpow ?_ (by norm_num)
  change ‖χ (ξ.stop H m (y,ω) * z)‖ₑ ≤ min 1 ‖ξ.stop H m (y,ω) * z‖ₑ
  refine le_min ?_ ?_
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_χ_le_one _)
  · unfold χ
    split <;> simp

def largeDrift (ξ : Noise d P) (H : Field d Ω) (ω : Ω) : ℝ :=
  (∫ y, ξ.drift (H (y,ω)) ∂base d) + ∫ a, above 0 (jump H ω a) ∂ξ.N ω

theorem approx_meas (hH : ξ.Predictable H) (ha : ξ.admissible H) (j : ℕ) :
    AEMeasurable (ξ.approx H j) P := by
  have hs := (hH.jump.truncate j).sample_meas ((hH.finite ha).mono fun _ h => (h.2 j).1)
  have hc := ((hH.jump.truncate j).realtest measurable_χ).measurable.stronglyMeasurable.integral_prod_right
    (ν := ξ.intensity)
  have hd := (show Measurable (Function.uncurry (fun y ω => ξ.drift (H (y,ω)))) from
    ξ.measurable_drift.comp hH.measurable).stronglyMeasurable.integral_prod_left
    (μ := base d)
  exact (hd.measurable.aemeasurable.add hs).sub hc.measurable.aemeasurable

end Noise

private theorem split_retain (j : ℕ) (r : ℝ) :
    above j r - above 0 r = above j (χ r) ∧ χ (above j r) = above j (χ r) := by
  have hz : above j 0 = 0 := by simp [above]
  by_cases h : |r| ≤ 1
  · have h0 : above 0 r = 0 := by simp [above, not_lt.mpr h]
    rw [h0, sub_zero, show χ r = r from ite_eq_left h]
    unfold above
    split <;> simp [χ, h]
  · have hf : 1 / ((j : ℝ) + 1) < |r| := lt_of_le_of_lt
      ((div_le_self zero_le_one (by simp))) (lt_of_not_ge h)
    rw [show χ r = 0 from ite_eq_right h, hz]
    rw [show above j r = r from ite_eq_left hf]
    simp [above, lt_of_not_ge h, χ, h]

/-- On a level event the stopped small jumps coincide with the original ones.
The random measure contributes the large jumps without compensation. -/
theorem Noise.approx_split (hH : ξ.Predictable H) (ha : ξ.admissible H) (m j : ℕ) :
    ∀ᵐ ω ∂P.restrict (ξ.levelEvent H m), ξ.approx H j ω =
      ξ.largeDrift H ω + ξ.centered (retain (ξ.small H m) j) ω := by
  filter_upwards [ae_restrict_of_ae (hH.finite ha), ae_restrict_mem (levelEvent_meas hH m)]
    with ω hw he
  have eq : retain (ξ.small H m) j ω =
      fun a => above j (jump H ω a) - above 0 (jump H ω a) := by
    funext a
    rw [(split_retain j _).1]
    exact congrArg (fun x => above j (χ (x*a.2))) (stopped_eq_of_mass_lt he a.1).symm
  have hc : (fun a => χ (above j (H (a.1,ω) * a.2))) = retain (ξ.small H m) j ω := by
    rw [eq]
    funext a
    exact (split_retain j _).2.trans (split_retain j _).1.symm
  unfold Noise.approx Noise.largeDrift Noise.centered
  rw [hc, eq, integral_sub (show Integrable (fun a => above j (jump H ω a)) (ξ.N ω)
    from (hw.2 j).1) (show Integrable (fun a => above 0 (jump H ω a)) (ξ.N ω)
    from (hw.2 0).1)]
  unfold jump
  ring

end LevyIntegration
