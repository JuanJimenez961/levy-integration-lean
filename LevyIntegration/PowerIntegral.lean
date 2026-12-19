module

public import LevyIntegration.CompensatedL2

@[expose] public section

/-!
# The compensated integral for exponents between one and two

Split the input into jumps of size at most one and jumps of size greater
than one. The first part has a square integrable compensated integral.
The second part has finite first moment and is retained at every cutoff.
Fatou's lemma passes the uniform moment bound to the limit.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {p : ℝ}

private theorem small_jump_square (hp2 : p ≤ 2) (x : ℝ) :
    ‖χ x‖ₑ ^ (2:ℝ) ≤ ‖x‖ₑ ^ p := by
  by_cases hx : |x| ≤ 1
  · have h : ‖x‖ₑ ≤ 1 := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hx
    rw [show χ x = x from ite_eq_left hx]
    exact ENNReal.rpow_le_rpow_of_exponent_ge h hp2
  · rw [show χ x = 0 from ite_eq_right hx, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
    exact zero_le

private theorem above_decompose (j : ℕ) (x : ℝ) :
    above j x = above j (χ x) + above 0 x := by
  by_cases hx : |x| ≤ 1
  · rw [show χ x = x from ite_eq_left hx, show above 0 x = 0 by
      simp [above, not_lt.mpr hx], add_zero]
  · have ht : 1 / ((j:ℝ) + 1) < |x| :=
      (div_le_self zero_le_one (by simp)).trans_lt (lt_of_not_ge hx)
    rw [show χ x = 0 from ite_eq_right hx, show above j x = x from ite_eq_left ht]
    simp [above, lt_of_not_ge hx]

private theorem centered_retain_split (hp : 1 ≤ p)
    (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞)
    (h₂ : (∫⁻ ω, ∫⁻ a, ‖χ (R ω a)‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) (j : ℕ) :
    ξ.centered (retain R j) =ᵐ[P]
      ξ.centered (retain (fun ω a => χ (R ω a)) j) + ξ.centered (retain R 0) := by
  let S : MarkField d Ω := fun ω a => χ (R ω a)
  have hs : ξ.RealPredictable S := hR.realtest measurable_χ
  have hS := hs.truncate j
  have hL := hR.truncate 0
  have hfS := retain_first_finite (by norm_num : (1:ℝ) ≤ 2) j (R := S) h₂
  have hfL := retain_first_finite hp 0 hf
  filter_upwards [hS.integrable_sample hfS, hL.integrable_sample hfL,
    hS.integrable_path hfS, hL.integrable_path hfL] with ω h₁ h₂ h₃ h₄
  have he : retain R j ω = fun a => retain S j ω a + retain R 0 ω a :=
    funext fun _ => above_decompose _ _
  change ξ.centered (retain R j) ω = ξ.centered (retain S j) ω + ξ.centered (retain R 0) ω
  unfold centered
  rw [he, integral_add h₁ h₂, integral_add h₃ h₄]
  ring

private theorem centered_retain_limit (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ I : Ω → ℝ, AEMeasurable I P ∧
      TendstoInMeasure P (fun j => ξ.centered (retain R j)) atTop I := by
  let S : MarkField d Ω := fun ω a => χ (R ω a)
  let L := ξ.centered (retain R 0)
  have hs : ξ.RealPredictable S := hR.realtest measurable_χ
  have h₂ : (∫⁻ ω, ∫⁻ a, ‖S ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top hf (lintegral_mono fun _ =>
      lintegral_mono fun _ => small_jump_square hp2 _)
  obtain ⟨Y, hY⟩ := exists_compensated hs h₂
  have hL : AEMeasurable L P :=
    ξ.centered_aemeasurable (hR.truncate 0) (retain_first_finite hp 0 hf)
  refine ⟨Y + L, hY.1.add hL, ?_⟩
  have h := hY.converges hs h₂
  have ht : TendstoInMeasure P (fun j => ξ.centered (retain S j) + L) atTop (Y + L) := by
    rw [tendstoInMeasure_iff_norm] at h ⊢
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h
  exact ht.congr (fun j => (centered_retain_split hp hR hf h₂ j).symm) (EventuallyEq.refl _ _)

/-- For 1 ≤ p ≤ 2, a finite expected integral of |R|^p suffices for existence
of the compensated integral and a bound on its p-th moment. -/
theorem compensated_power (ξ : Noise d P) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0, ∀ {R : MarkField d Ω}, ξ.RealPredictable R →
      (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞ →
      ∃ I : Ω → ℝ, AEMeasurable I P ∧
        TendstoInMeasure P (fun j => ξ.centered (retain R j)) atTop I ∧
        (∫⁻ ω, ‖I ω‖ₑ ^ p ∂P) ≤ C * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P := by
  obtain ⟨C, hC⟩ := ξ.centered_moment ξ.isometry hp hp2
  refine ⟨C, ?_⟩
  intro R hR hf
  obtain ⟨I, hm, ht⟩ := centered_retain_limit hp hp2 hR hf
  refine ⟨I, hm, ht, ?_⟩
  obtain ⟨φ, _, hlim⟩ := ht.exists_seq_tendsto_ae
  let Y := fun j ω => ‖ξ.centered (retain R (φ j)) ω‖ₑ ^ p
  have hY (j : ℕ) : AEMeasurable (Y j) P :=
    (ξ.centered_aemeasurable (hR.truncate (φ j))
      (retain_first_finite hp (φ j) hf)).eNorm.pow_const p
  calc
    _ = ∫⁻ ω, liminf (fun j => Y j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      exact (hω.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Y j ω ∂P) atTop := lintegral_liminf_le' hY
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall fun j =>
      (hC (hR.truncate (φ j)) (retain_first_finite hp (φ j) hf)).trans
        (mul_le_mul' le_rfl (retain_power_le (zero_lt_one.trans_le hp) (φ j) ξ R))).frequently

end LevyIntegration.Noise
