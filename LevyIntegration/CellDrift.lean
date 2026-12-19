module

public import LevyIntegration.CellExistence
public import LevyIntegration.CellSimple
public import LevyIntegration.Extension

@[expose] public section

/-! # Finite variation on a fine partition

For a fixed cutoff the drift and compensator are uniformly bounded on
the finite range of a simple field. Their total squared contribution
over a partition tends to zero as the largest cell measure tends to zero.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {D : Set (ST d)}

private theorem cell_compensation_bound (j : ℕ) (x : ℝ) :
    ‖χ (above j x)‖ₑ ≤ ((j : ℝ≥0∞) + 1) ^ (2 : ℝ) * (min 1 ‖x‖ₑ) ^ (2 : ℝ) := by
  refine le_trans ?_ (above_count_bound j x)
  by_cases h : 1 / ((j : ℝ) + 1) < |x|
  · rw [ite_eq_left h, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_χ_le_one _)
  · simp only [above, ite_eq_right h]
    simp [χ]

private theorem drift_approx_bound (hH : ξ.Predictable H) (j : ℕ) (ω : Ω) :
    ‖ξ.approx H j ω - (∫ a, retain (jump H) j ω a ∂ξ.N ω)‖ₑ ≤
      (1 + ((j : ℝ≥0∞) + 1) ^ (2 : ℝ)) * ξ.mass H ω := by
  let _ := ξ.sigmaFinite
  have hc : ((j : ℝ≥0∞) + 1) ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)
  unfold approx retain jump
  rw [sub_right_comm, add_sub_cancel_right, add_mul, one_mul]
  refine eNorm_sub_le.trans (add_le_add ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun _ => le_self_add)) ((eNorm_integral_le_lintegral_eNorm _).trans ?_))
  refine le_trans (b := ∫⁻ a : ST d × ℝ, ((j : ℝ≥0∞) + 1) ^ (2 : ℝ) *
    (min 1 ‖H (a.1,ω) * a.2‖ₑ) ^ (2 : ℝ) ∂ξ.intensity)
    (lintegral_mono fun _ => cell_compensation_bound _ _) ?_
  have hm : Measurable (fun a : ST d × ℝ => (min 1 ‖H (a.1,ω) * a.2‖ₑ) ^ (2:ℝ)) :=
    (measurable_const.min (hH.jump.path ω).eNorm).pow_const _
  rw [lintegral_const_mul' _ _ hc, intensity, lintegral_prod _ hm.aemeasurable]
  exact mul_le_mul' le_rfl (lintegral_mono fun _ => le_add_self)

private theorem SimpleField.drift_density_bound (hH : ξ.SimpleField H) (j : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ B : Set (ST d), MeasurableSet B → ∀ ω,
      ‖ξ.approx ((Prod.fst ⁻¹' B).indicator H) j ω -
       (∫ a, retain (jump ((Prod.fst ⁻¹' B).indicator H)) j ω a ∂ξ.N ω)‖ₑ ≤ A * base d B := by
  let M := hH.2.1.toFinset.sup ξ.characteristic
  have hu : M ≠ ∞ := ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr
    fun x _ => lt_top_iff_ne_top.mpr (ξ.characteristic_finite x))
  have hc : ((j : ℝ≥0∞) + 1) ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)
  refine ⟨(1 + ((j : ℝ≥0∞) + 1) ^ (2 : ℝ)) * M,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hc⟩) hu,
    fun B hB ω => ?_⟩
  rw [mul_assoc]
  refine (drift_approx_bound (hH.1.cell hB) j ω).trans (mul_le_mul' le_rfl ?_)
  rw [← lintegral_indicator_const hB M]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ B
  · rw [indicator_of_mem (show (y,ω) ∈ Prod.fst ⁻¹' B from hy), indicator_of_mem hy]
    exact Finset.le_sup (hH.2.1.mem_toFinset.mpr (mem_range_self (y,ω)))
  · rw [indicator_of_notMem (show (y,ω) ∉ Prod.fst ⁻¹' B from hy), ξ.characteristic_zero]
    exact zero_le

/-- A common mesh bound works for all samples and every partition of D. -/
theorem SimpleField.drift_mesh (hH : ξ.SimpleField H) (hf : base d D ≠ ∞)
    (j : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ {n : ℕ} (C : CellPartition D n),
      (∀ i, base d (C.cell i) ≤ ε) → ∀ ω,
      (∑ i, ‖ξ.approx ((Prod.fst ⁻¹' C.cell i).indicator H) j ω -
        (∫ a, retain (jump ((Prod.fst ⁻¹' C.cell i).indicator H)) j ω a ∂ξ.N ω)‖ₑ ^ (2:ℕ)) ≤ δ := by
  obtain ⟨A,ha,hbound⟩ := hH.drift_density_bound j
  let ε := δ / (A ^ 2 * base d D)
  refine ⟨ε, ENNReal.div_pos hδ.ne' (ENNReal.mul_ne_top (ENNReal.pow_ne_top ha) hf),
    fun {n} C hC ω => ?_⟩
  calc
    _ ≤ ∑ i, A ^ 2 * base d (C.cell i) * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (pow_le_pow_left₀ zero_le (hbound (C.cell i) (C.meas i) ω) 2).trans ?_
      rw [mul_pow, sq (base d (C.cell i)), ← mul_assoc]
      exact mul_le_mul' le_rfl (hC i)
    _ = A ^ 2 * base d D * ε := by rw [← Finset.sum_mul, ← Finset.mul_sum, C.sum_measure]
    _ ≤ δ := ENNReal.mul_div_le

end LevyIntegration.Noise
