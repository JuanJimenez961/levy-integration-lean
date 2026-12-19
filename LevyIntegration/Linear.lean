module

public import LevyIntegration.RealMark
public import LevyIntegration.CenteredMoment

@[expose] public section

/-!
# Linearity of the cutoff approximations in the limit

The discrepancy between the three cutoffs is a compensated integral.
Its integrand vanishes eventually at each mark. The truncated second
moments of the inputs give an integrable bound for its square.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

private def discrepancy (j : ℕ) (x y : ℝ) := above j x - above j y - above j (x-y)

private def truncatedSum (x y : ℝ) : ℝ≥0∞ :=
  (min 1 ‖x‖ₑ) ^ (2:ℝ) + (min 1 ‖y‖ₑ) ^ (2:ℝ) + (min 1 ‖x-y‖ₑ) ^ (2:ℝ)

private theorem above_remainder (j : ℕ) (x : ℝ) :
    above j x - x = χ (above j x) - χ x ∧ |above j x - x| ≤ min 1 |x| := by
  by_cases h : 1 / ((j:ℝ)+1) < |x|
  · simp [-one_div, above, h]
  · have hx : |x| ≤ 1 := (le_of_not_gt h).trans (div_le_self zero_le_one (by simp))
    simp [-one_div, above, h, χ, hx]

private theorem discrepancy_eq (j : ℕ) (x y : ℝ) :
    discrepancy j x y = χ (above j x) - χ (above j y) - χ (above j (x-y)) +
      (χ (x-y) - χ x + χ y) := by
  unfold discrepancy
  linarith only [(above_remainder j x).1, (above_remainder j y).1, (above_remainder j (x-y)).1]

private theorem discrepancy_abs (j : ℕ) (x y : ℝ) :
    |discrepancy j x y| ≤ min 1 |x| + min 1 |y| + min 1 |x-y| := by
  have he : discrepancy j x y = (above j x - x) - (above j y - y) -
      (above j (x-y) - (x-y)) := by unfold discrepancy; ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (above_remainder j x).2 (above_remainder j y).2))
    (above_remainder j (x-y)).2)

private theorem discrepancy_square (j : ℕ) (x y : ℝ) :
    ‖discrepancy j x y‖ₑ ^ (2:ℝ) ≤ 3 * truncatedSum x y := by
  have h : |discrepancy j x y| ^ 2 ≤
      3 * ((min 1 |x|) ^ 2 + (min 1 |y|) ^ 2 + (min 1 |x-y|) ^ 2) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (discrepancy_abs j x y) 2).trans ?_
    nlinarith only [sq_nonneg (min 1 |x| - min 1 |y|),
      sq_nonneg (min 1 |x| - min 1 |x-y|), sq_nonneg (min 1 |y| - min 1 |x-y|)]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)] at he
  simp only [ENNReal.ofReal_pow (abs_nonneg _),
    ENNReal.ofReal_pow (le_min zero_le_one (abs_nonneg _)), ENNReal.ofReal_min,
    ENNReal.ofReal_one, ← Real.eNorm_eq_ofReal_abs] at he
  norm_num [truncatedSum, ENNReal.rpow_two] at he ⊢
  exact he

private theorem discrepancy_first (j : ℕ) (x y : ℝ) :
    ‖discrepancy j x y‖ₑ ≤ (3 * ((j:ℝ≥0∞)+1) ^ (2:ℝ)) * truncatedSum x y := by
  by_cases h : discrepancy j x y = 0
  · simp [h]
  have h3 : ‖discrepancy j x y‖ₑ ≤ 3 := by
    have ha : |discrepancy j x y| ≤ 3 := by
      linarith only [discrepancy_abs j x y, min_le_left 1 |x|, min_le_left 1 |y|,
        min_le_left 1 |x-y|]
    simpa only [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal ha
  have h1 (z : ℝ) (hz : 1 / ((j:ℝ)+1) < |z|) (hb : (min 1 ‖z‖ₑ) ^ (2:ℝ) ≤ truncatedSum x y) :
      1 ≤ ((j:ℝ≥0∞)+1) ^ (2:ℝ) * truncatedSum x y := by
    have hc := above_count_bound j z
    rw [ite_eq_left hz] at hc
    exact hc.trans (mul_le_mul' le_rfl hb)
  rw [mul_assoc]
  refine h3.trans (le_mul_of_one_le_right' ?_)
  by_cases hx : 1 / ((j:ℝ)+1) < |x|
  · exact h1 x hx (le_self_add.trans le_self_add)
  by_cases hy : 1 / ((j:ℝ)+1) < |y|
  · exact h1 y hy (le_add_self.trans le_self_add)
  by_cases hz : 1 / ((j:ℝ)+1) < |x-y|
  · exact h1 (x-y) hz le_add_self
  exact (h (by simp [-one_div, discrepancy, above, hx, hy, hz])).elim

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω}

/-- Failure of the mark cutoff to commute with subtraction. -/
def subError (H G : Field d Ω) (j : ℕ) : MarkField d Ω :=
  fun ω a => retain (jump H) j ω a - retain (jump G) j ω a - retain (jump (H-G)) j ω a

omit [MeasurableSpace Ω] in
private theorem subError_eq (H G : Field d Ω) (j : ℕ) (ω : Ω) (a : Mark d) :
    subError H G j ω a = discrepancy j (jump H ω a) (jump G ω a) := by
  simp only [subError, retain, discrepancy, jump, Pi.sub_apply, sub_mul]

private theorem subError_pred (hH : ξ.Predictable H) (hG : ξ.Predictable G) (j : ℕ) :
    ξ.RealPredictable (subError H G j) :=
  ((hH.jump.truncate j).difference (hG.jump.truncate j)).difference
    ((hH.sub hG).jump.truncate j)

private theorem sampled_meas (hH : ξ.Predictable H) :
    Measurable (Function.uncurry (sampled H)) :=
  (measurable_const.min hH.jump.measurable.eNorm).pow_const _

private theorem sampled_path_le (hH : ξ.Predictable H) (ω : Ω) :
    (∫⁻ a, sampled H ω a ∂ξ.intensity) ≤ ∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (sampled H ω) := (sampled_meas hH).comp measurable_prodMk_left
  rw [Noise.intensity, lintegral_prod _ hm.aemeasurable]
  exact lintegral_mono fun _ => le_add_self

private def correctionSub (H G : Field d Ω) : MarkField d Ω :=
  fun ω a => χ (jump H ω a - jump G ω a) - χ (jump H ω a) + χ (jump G ω a)

private theorem correctionSub_integrable (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (aH : ξ.admissible H) (aG : ξ.admissible G) :
    ∀ᵐ ω ∂P, Integrable (correctionSub H G ω) ξ.intensity := by
  filter_upwards [aH, aG] with ω hm hn
  have mh := hH.jump.path ω
  have mg := hG.jump.path ω
  have mc : Measurable (correctionSub H G ω) :=
    ((measurable_χ.comp (mh.sub mg)).sub (measurable_χ.comp mh)).add (measurable_χ.comp mg)
  refine ⟨mc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lt_top_iff_ne_top]
  have hs : Measurable (sampled H ω) := (sampled_meas hH).comp measurable_prodMk_left
  have h16 : (16:ℝ≥0∞) ≠ ∞ := by norm_num
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h16 (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top hm (sampled_path_le hH ω), ne_top_of_le_ne_top hn (sampled_path_le hG ω)⟩)) ?_
  rw [← lintegral_add_left hs, ← lintegral_const_mul' _ _ h16]
  exact lintegral_mono fun a =>
    le_self_add.trans (cutoff_error_le (jump H ω a) (jump G ω a))

/-- For each cutoff the drift error is exactly the missing compensator. -/
theorem Noise.approx_sub_eq_centered (ξ : Noise d P) {H G : Field d Ω}
    (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (aH : ξ.admissible H) (aG : ξ.admissible G) (j : ℕ) :
    (fun ω => ξ.approx H j ω - ξ.approx G j ω - ξ.approx (H-G) j ω) =ᵐ[P]
      ξ.centered (subError H G j) := by
  let _ := ξ.sigmaFinite
  have aX := Noise.admissible_sub hH.measurable hG.measurable aH aG
  filter_upwards [hH.finite aH, hG.finite aG, (hH.sub hG).finite aX,
    correctionSub_integrable hH hG aH aG] with ω fH fG fX hC
  have hd : (∫ y, ξ.drift ((H-G) (y,ω)) ∂base d) =
      (∫ y, ξ.drift (H (y,ω)) ∂base d) - (∫ y, ξ.drift (G (y,ω)) ∂base d) +
        ∫ a, correctionSub H G ω a ∂ξ.intensity := by
    rw [Noise.intensity, integral_prod _ hC, ← integral_sub fH.1 fG.1,
      ← integral_add (fH.1.sub' fG.1) hC.integral_prod_left]
    exact integral_congr_ae (ae_of_all _ fun y => ξ.drift_sub _ _)
  have hn : (∫ a, subError H G j ω a ∂ξ.N ω) =
      (∫ a, retain (jump H) j ω a ∂ξ.N ω) - (∫ a, retain (jump G) j ω a ∂ξ.N ω) -
        ∫ a, retain (jump (H-G)) j ω a ∂ξ.N ω := by
    exact (integral_sub ((fH.2 j).1.sub' (fG.2 j).1) (fX.2 j).1).trans
      (congrArg (fun a => a - ∫ b, retain (jump (H-G)) j ω b ∂ξ.N ω)
        (integral_sub (fH.2 j).1 (fG.2 j).1))
  have hi : (∫ a, subError H G j ω a ∂ξ.intensity) =
      (∫ a, χ (retain (jump H) j ω a) ∂ξ.intensity) -
      (∫ a, χ (retain (jump G) j ω a) ∂ξ.intensity) -
      (∫ a, χ (retain (jump (H-G)) j ω a) ∂ξ.intensity) +
        ∫ a, correctionSub H G ω a ∂ξ.intensity := by
    have hei (a : Mark d) : subError H G j ω a =
        χ (retain (jump H) j ω a) - χ (retain (jump G) j ω a) -
        χ (retain (jump (H-G)) j ω a) + correctionSub H G ω a := by
      rw [subError_eq, discrepancy_eq]
      simp only [correctionSub, jump, retain, Pi.sub_apply, sub_mul]
    simp_rw [hei]
    unfold retain jump
    rw [integral_add (((fH.2 j).2.sub' (fG.2 j).2).sub' (fX.2 j).2) hC,
      integral_sub ((fH.2 j).2.sub' (fG.2 j).2) (fX.2 j).2, integral_sub (fH.2 j).2 (fG.2 j).2]
  unfold Noise.approx Noise.centered
  rw [hd, hn, hi]
  unfold retain jump
  ring

/-- Product-space majorant for both moment orders of the error. -/
private theorem truncatedSum_finite (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (mH : (∫⁻ ω, ∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d ∂P) ≠ ∞)
    (mG : (∫⁻ ω, ∫⁻ y, ξ.characteristic (G (y,ω)) ∂base d ∂P) ≠ ∞) :
    (∫⁻ z : Ω × Mark d, truncatedSum (jump H z.1 z.2) (jump G z.1 z.2) ∂P.prod ξ.intensity) ≠ ∞ := by
  have hs {U : Field d Ω} (hU : ξ.Predictable U)
      (mU : (∫⁻ ω, ∫⁻ y, ξ.characteristic (U (y,ω)) ∂base d ∂P) ≠ ∞) :
      (∫⁻ z, Function.uncurry (sampled U) z ∂P.prod ξ.intensity) ≠ ∞ := by
    rw [lintegral_prod _ (sampled_meas hU).aemeasurable]
    exact ne_top_of_le_ne_top mU (lintegral_mono (sampled_path_le hU))
  let T := fun z : Ω × Mark d => sampled H z.1 z.2 + sampled G z.1 z.2
  have hT : (∫⁻ z, T z ∂P.prod ξ.intensity) ≠ ∞ := by
    change (∫⁻ z, Function.uncurry (sampled H) z + Function.uncurry (sampled G) z
      ∂P.prod ξ.intensity) ≠ ∞
    rw [lintegral_add_left (sampled_meas hH)]
    exact ENNReal.add_ne_top.mpr ⟨hs hH mH, hs hG mG⟩
  have ht : Measurable T := (sampled_meas hH).add (sampled_meas hG)
  have h16 : (16:ℝ≥0∞) ≠ ∞ := by norm_num
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hT, ENNReal.mul_ne_top h16 hT⟩) ?_
  rw [← lintegral_const_mul' _ _ h16, ← lintegral_add_left ht]
  exact lintegral_mono fun z => add_le_add le_rfl
    (le_add_self.trans (cutoff_error_le (jump H z.1 z.2) (jump G z.1 z.2)))

private theorem subError_tendsto (ξ : Noise d P) (his : ξ.Isometry) {H G : Field d Ω}
    (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (mH : (∫⁻ ω, ∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d ∂P) ≠ ∞)
    (mG : (∫⁻ ω, ∫⁻ y, ξ.characteristic (G (y,ω)) ∂base d ∂P) ≠ ∞) :
    TendstoInMeasure P (fun j => ξ.centered (subError H G j)) atTop (fun _ => 0) := by
  let E := subError H G
  let T := fun z : Ω × Mark d => truncatedSum (jump H z.1 z.2) (jump G z.1 z.2)
  let F := fun j (z : Ω × Mark d) => ‖E j z.1 z.2‖ₑ ^ (2:ℝ)
  have hE (j : ℕ) : ξ.RealPredictable (E j) := subError_pred hH hG j
  have hT : (∫⁻ z, T z ∂P.prod ξ.intensity) ≠ ∞ := truncatedSum_finite hH hG mH mG
  have hF (j : ℕ) : Measurable (F j) := (hE j).measurable.eNorm.pow_const _
  have h1 (j : ℕ) : (∫⁻ ω, ∫⁻ a, ‖E j ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
    have hc : 3 * ((j:ℝ≥0∞)+1) ^ (2:ℝ) ≠ ∞ := by finiteness
    rw [← lintegral_prod (fun z : Ω × Mark d => ‖E j z.1 z.2‖ₑ)
      (hE j).measurable.eNorm.aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hT) ?_
    rw [← lintegral_const_mul' _ _ hc]
    apply lintegral_mono
    intro z
    dsimp only [E, T]
    rw [subError_eq]
    exact discrepancy_first _ _ _
  have h2 : Tendsto (fun j => ∫⁻ z, F j z ∂P.prod ξ.intensity) atTop (𝓝 0) := by
    have hc : (3:ℝ≥0∞) ≠ ∞ := by norm_num
    have hb : (∫⁻ z, 3 * T z ∂P.prod ξ.intensity) ≠ ∞ := by
      rw [lintegral_const_mul' _ _ hc]
      exact ENNReal.mul_ne_top hc hT
    suffices ht : Tendsto (fun j => ∫⁻ z, F j z ∂P.prod ξ.intensity) atTop
        (𝓝 (∫⁻ _ : Ω × Mark d, (0:ℝ≥0∞) ∂P.prod ξ.intensity)) by simpa using ht
    refine tendsto_lintegral_of_dominated_convergence (fun z => 3 * T z) hF
      (fun j => ae_of_all _ fun z => ?_) hb (ae_of_all _ fun z => ?_)
    · dsimp only [F,E,T]
      rw [subError_eq]
      exact discrepancy_square _ _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_above (jump H z.1 z.2), eventually_above (jump G z.1 z.2),
        eventually_above (jump H z.1 z.2 - jump G z.1 z.2)] with j hj hg hx
      simp only [F, E, subError_eq, discrepancy, hj, hg, hx, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hcent : Tendsto (fun j => ∫⁻ ω, ‖ξ.centered (E j) ω‖ₑ ^ (2:ℝ) ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => bot_le) (fun j => ?_)
    rw [lintegral_prod _ (hF j).aemeasurable]
    exact his (hE j) (h1 j)
  have hp : (2:ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2:ℝ≥0∞) ≠ ∞ := by norm_num
  apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp ht
  have hm (j : ℕ) : AEStronglyMeasurable (ξ.centered (subError H G j) - fun _ => 0) P :=
    ((ξ.centered_aemeasurable (hE j) (h1 j)).sub aemeasurable_const).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ht (hm _)]
  simpa only [E, Pi.sub_apply, sub_zero, ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1 / 2)] using
      hcent.ennrpow_const (1 / 2)

theorem Noise.approx_sub_tendsto (ξ : Noise d P) (his : ξ.Isometry) {H G : Field d Ω}
    (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (mH : (∫⁻ ω, ∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d ∂P) ≠ ∞)
    (mG : (∫⁻ ω, ∫⁻ y, ξ.characteristic (G (y,ω)) ∂base d ∂P) ≠ ∞) :
    TendstoInMeasure P (fun j ω => ξ.approx H j ω - ξ.approx G j ω - ξ.approx (H-G) j ω)
      atTop (fun _ => 0) := by
  have aH : ξ.admissible H :=
    (ae_lt_top (ξ.measurable_characteristic.comp hH.measurable).lintegral_prod_left' mH).mono
      fun _ h => h.ne
  have aG : ξ.admissible G :=
    (ae_lt_top (ξ.measurable_characteristic.comp hG.measurable).lintegral_prod_left' mG).mono
      fun _ h => h.ne
  exact (subError_tendsto ξ his hH hG mH mG).congr
    (fun j => (ξ.approx_sub_eq_centered hH hG aH aG j).symm) EventuallyEq.rfl

end LevyIntegration
