module

public import LevyIntegration.LocalMoment
public import LevyIntegration.MeanSquare

@[expose] public section

/-!
# The compensated integral for square-integrable predictable fields

The retained fields have finite first moments. Their centered integrals form
a Cauchy sequence in mean square. The limit inherits the comparison with
every integrable predictable field by Fatou's lemma.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R F G : MarkField d Ω} {I : Ω → ℝ}

/-- An L² random variable that satisfies the contraction bound against
centered integrals of all integrable predictable fields. -/
def CompensatedL2 (ξ : Noise d P) (R : MarkField d Ω) (I : Ω → ℝ) : Prop :=
  AEMeasurable I P ∧ (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) ≠ ∞ ∧
  ∀ {F : MarkField d Ω}, ξ.RealPredictable F →
    (∫⁻ ω, ∫⁻ a, ‖F ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ →
    (∫⁻ ω, ‖ξ.centered F ω - I ω‖ₑ ^ (2:ℝ) ∂P) ≤
      ∫⁻ ω, ∫⁻ a, ‖F ω a - R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P

/-- The isometry bound applied to a difference of integrable fields. -/
theorem centered_difference_le (hF : ξ.RealPredictable F) (hG : ξ.RealPredictable G)
    (hf : (∫⁻ ω, ∫⁻ a, ‖F ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (hg : (∫⁻ ω, ∫⁻ a, ‖G ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    (∫⁻ ω, ‖ξ.centered F ω - ξ.centered G ω‖ₑ ^ (2:ℝ) ∂P) ≤
      ∫⁻ ω, ∫⁻ a, ‖F ω a - G ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P := by
  let D := fun ω a => F ω a - G ω a
  have hd : (∫⁻ ω, ∫⁻ a, ‖D ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) ?_
    have hm : Measurable (fun ω => ∫⁻ a, ‖F ω a‖ₑ ∂ξ.intensity) :=
      hF.measurable.eNorm.lintegral_prod_right'
    rw [← lintegral_add_left hm]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← lintegral_add_left (hF.path ω).eNorm]
    exact lintegral_mono fun _ => eNorm_sub_le
  refine le_of_eq_of_le ?_ (ξ.isometry (hF.difference hG) hd)
  apply lintegral_congr_ae
  filter_upwards [hF.integrable_sample hf, hG.integrable_sample hg,
    hF.integrable_path hf, hG.integrable_path hg] with ω h₁ h₂ h₃ h₄
  unfold centered
  rw [integral_sub h₁ h₂, integral_sub h₃ h₄, sub_sub_sub_comm]

/-- Mean squared amplitude between two truncation levels. -/
def retainedGap (ξ : Noise d P) (R : MarkField d Ω) (i j : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ a, ‖retain R i ω a - retain R j ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P

theorem retainedGap_tendsto {R : MarkField d Ω} (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    Tendsto (fun ij : ℕ × ℕ => ξ.retainedGap R ij.1 ij.2) atTop (𝓝 0) := by
  let F := fun ij : ℕ × ℕ => fun z : Ω × Mark d =>
    ‖retain R ij.1 z.1 z.2 - retain R ij.2 z.1 z.2‖ₑ ^ (2:ℝ)
  have hm (ij : ℕ × ℕ) : Measurable (F ij) :=
    ((hR.truncate ij.1).difference (hR.truncate ij.2)).measurable.eNorm.pow_const _
  have hb : Measurable (fun z : Ω × Mark d => ‖R z.1 z.2‖ₑ ^ (2:ℝ)) :=
    hR.measurable.eNorm.pow_const (2 : ℝ)
  have hfin : (∫⁻ z, ‖R z.1 z.2‖ₑ ^ (2:ℝ) ∂P.prod ξ.intensity) ≠ ∞ := by
    rw [lintegral_prod _ hb.aemeasurable]
    exact hf
  have h : Tendsto (fun ij => ∫⁻ z, F ij z ∂P.prod ξ.intensity) atTop
      (𝓝 (∫⁻ _ : Ω × Mark d, (0:ℝ≥0∞) ∂P.prod ξ.intensity)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
      (Eventually.of_forall fun ij => ae_of_all _ fun z => ?_) hfin (ae_of_all _ fun z => ?_)
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      unfold retain above
      split <;> split <;> simp
    · obtain ⟨j,hj⟩ := eventually_atTop.mp (eventually_above (R z.1 z.2))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (j,j)] with ij hij
      simp only [F, retain, hj _ hij.1, hj _ hij.2, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [lintegral_zero] at h
  exact h.congr fun ij => lintegral_prod _ (hm ij).aemeasurable

private theorem retain_cauchy (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    Tendsto (fun j : ℕ × ℕ => ∫⁻ ω,
      ‖ξ.centered (retain R j.1) ω - ξ.centered (retain R j.2) ω‖ₑ ^ (2:ℝ) ∂P)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (retainedGap_tendsto hR hf)
    (fun _ => bot_le) (fun j => ?_)
  exact centered_difference_le (hR.truncate j.1) (hR.truncate j.2)
    (retain_first_finite (by norm_num) _ hf) (retain_first_finite (by norm_num) _ hf)

private theorem retain_compare_le (x y : ℝ) (j : ℕ) :
    ‖x - above j y‖ₑ ^ (2:ℝ) ≤ 2 * (‖x - y‖ₑ ^ (2:ℝ) + ‖y‖ₑ ^ (2:ℝ)) := by
  have h : ‖x - above j y‖ₑ ≤ ‖x - y‖ₑ + ‖y‖ₑ := by
    unfold above
    split
    · exact le_self_add
    · rw [sub_zero]
      simpa using eNorm_add_le (x - y) y
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simpa only [show (2:ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow ‖x - y‖ₑ ‖y‖ₑ
    (show (1:ℝ) ≤ 2 by norm_num)

private theorem retain_compare (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hF : ξ.RealPredictable F)
    (hd : (∫⁻ ω, ∫⁻ a, ‖F ω a - R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    Tendsto (fun j => ∫⁻ ω, ∫⁻ a, ‖F ω a - retain R j ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P)
      atTop (𝓝 (∫⁻ ω, ∫⁻ a, ‖F ω a - R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P)) := by
  let U := fun (j : ℕ) (z : Ω × Mark d) =>
    ‖F z.1 z.2 - retain R j z.1 z.2‖ₑ ^ (2:ℝ)
  let V := fun z : Ω × Mark d => ‖F z.1 z.2 - R z.1 z.2‖ₑ ^ (2:ℝ)
  let Y := fun z : Ω × Mark d => ‖R z.1 z.2‖ₑ ^ (2:ℝ)
  have hU : ∀ j, Measurable (U j) := fun j =>
    (hF.difference (hR.truncate j)).measurable.eNorm.pow_const _
  have hV : Measurable V := (hF.difference hR).measurable.eNorm.pow_const _
  have hY : Measurable Y := hR.measurable.eNorm.pow_const _
  have hb : (∫⁻ z, 2 * (V z + Y z) ∂P.prod ξ.intensity) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞), lintegral_add_left hV,
      lintegral_prod _ hV.aemeasurable, lintegral_prod _ hY.aemeasurable]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hd,hf⟩)
  have ht : Tendsto (fun j => ∫⁻ z, U j z ∂P.prod ξ.intensity)
      atTop (𝓝 (∫⁻ z, V z ∂P.prod ξ.intensity)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun z => 2 * (V z + Y z)) hU
      (fun j => ae_of_all _ fun z => retain_compare_le _ _ _) hb (ae_of_all _ fun z => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_above (R z.1 z.2)] with j hj
    simp only [U,V,retain,hj]
  simp_rw [lintegral_prod _ (hU _).aemeasurable, lintegral_prod _ hV.aemeasurable] at ht
  exact ht

/-- Existence of an L² compensated integral for any predictable marked
integrand with finite expected integral of its square. -/
theorem exists_compensated (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ I : Ω → ℝ, ξ.CompensatedL2 R I := by
  let _ := ξ.isProbability
  let X := fun j => ξ.centered (retain R j)
  have h1 := fun j => retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) j hf
  have hm : ∀ j, AEMeasurable (X j) P := fun j =>
    ξ.centered_aemeasurable (hR.truncate j) (h1 j)
  have h2 : ∀ j, (∫⁻ ω, ‖X j ω‖ₑ ^ (2:ℝ) ∂P) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top hf ((ξ.isometry (hR.truncate j) (h1 j)).trans
      (retain_power_le (by norm_num) j ξ R))
  obtain ⟨I,hI,hI',hl⟩ := exists_square_limit hm h2 (retain_cauchy hR hf)
  refine ⟨I,hI,hI',?_⟩
  intro F hF hff
  by_cases hd : (∫⁻ ω, ∫⁻ a, ‖F ω a - R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) = ∞
  · rw [hd]
    exact le_top
  obtain ⟨φ,hφ,hlim⟩ := (measure_of_square_limit hm hI hl).exists_seq_tendsto_ae
  let Y := fun j ω => ‖ξ.centered F ω - X (φ j) ω‖ₑ ^ (2:ℝ)
  have hY : ∀ j, AEMeasurable (Y j) P := fun j =>
    ((ξ.centered_aemeasurable hF hff).sub (hm (φ j))).eNorm.pow_const _
  let B := fun j => ∫⁻ ω, ∫⁻ a, ‖F ω a - retain R (φ j) ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P
  calc
    _ = ∫⁻ ω, liminf (fun j => Y j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      exact ((tendsto_const_nhds.sub hω).eNorm.ennrpow_const 2).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Y j ω ∂P) atTop := lintegral_liminf_le' hY
    _ ≤ liminf B atTop := liminf_le_liminf (Eventually.of_forall fun j =>
        centered_difference_le hF (hR.truncate (φ j)) hff (h1 (φ j)))
    _ = _ := ((retain_compare hR hf hF hd).comp hφ.tendsto_atTop).liminf_eq

/-- The canonical retained sequence converges to any integral satisfying
the contraction bound, in mean square. -/
theorem CompensatedL2.square_limit (hI : ξ.CompensatedL2 R I) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    Tendsto (fun j => ∫⁻ ω, ‖ξ.centered (retain R j) ω - I ω‖ₑ ^ (2:ℝ) ∂P)
      atTop (𝓝 0) := by
  have hzero : (∫⁻ ω, ∫⁻ a, ‖R ω a - R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) = 0 := by
    simp [ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ht := retain_compare hR hf hR (hzero.trans_ne ENNReal.zero_ne_top)
  rw [hzero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun j => ?_)
  refine (hI.2.2 (hR.truncate j) (retain_first_finite (by norm_num) j hf)).trans_eq ?_
  exact lintegral_congr fun _ => lintegral_congr fun _ =>
    congrArg (fun x : ℝ≥0∞ => x ^ (2:ℝ)) (eNorm_sub_rev _ _)

/-- In particular, the retained integrals converge in probability. -/
theorem CompensatedL2.converges (hI : ξ.CompensatedL2 R I) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    TendstoInMeasure P (fun j => ξ.centered (retain R j)) atTop I :=
  measure_of_square_limit (fun j => ξ.centered_aemeasurable (hR.truncate j)
    (retain_first_finite (by norm_num) j hf)) hI.1 (hI.square_limit hR hf)

/-- Uniqueness up to equality almost surely follows from the common limit. -/
theorem CompensatedL2.ae_eq {J : Ω → ℝ} (hI : ξ.CompensatedL2 R I)
    (hJ : ξ.CompensatedL2 R J) (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    I =ᵐ[P] J := by
  let _ := ξ.isProbability
  exact tendstoInMeasure_ae_unique (hI.converges hR hf) (hJ.converges hR hf)

end LevyIntegration.Noise
