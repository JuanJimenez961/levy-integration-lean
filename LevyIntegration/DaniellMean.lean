module

public import LevyIntegration.SimpleFields
import LevyIntegration.CanonicalBase

@[expose] public section

/-!
# The Daniell mean

The distance to zero in probability is E[min(1, |I|)]. Taking its
supremum over simple predictable integrands dominated by the error gives
the same convergence criterion as testing all sequences of such inputs.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G F : Field d Ω} {I : Ω → ℝ}

/-- The supremum is over all representatives of the simple integrals. -/
def daniellMean (ξ : Noise d P) (H : Field d Ω) : ℝ≥0∞ :=
  ⨆ (F : Field d Ω) (_ : ξ.SimpleField F) (_ : ∀ z, |F z| ≤ |H z|)
    (I : Ω → ℝ) (_ : ξ.IsIntegral F I), ∫⁻ ω, min 1 ‖I ω‖ₑ ∂P

theorem integral_mean_le (hF : ξ.SimpleField F) (hdom : ∀ z, |F z| ≤ |H z|)
    (hI : ξ.IsIntegral F I) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ ξ.daniellMean H :=
  le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hdom
    (le_iSup_of_le I (le_iSup_of_le hI le_rfl))))

theorem daniellMean_mono (ξ : Noise d P) (h : ∀ z, |G z| ≤ |H z|) :
    ξ.daniellMean G ≤ ξ.daniellMean H := by
  unfold daniellMean
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hf =>
    iSup_le fun I => iSup_le fun hI => ?_
  exact integral_mean_le hF (fun z => (hf z).trans (h z)) hI

theorem daniellMean_le_one (ξ : Noise d P) (H : Field d Ω) : ξ.daniellMean H ≤ 1 := by
  let _ := ξ.isProbability
  unfold daniellMean
  refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun I => iSup_le fun _ => ?_
  calc
    _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun _ => min_le_left _ _
    _ = 1 := by simp

private theorem mean_le_level [IsProbabilityMeasure P] (I : Ω → ℝ) (δ : ℝ≥0∞) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ δ + P {ω | δ ≤ ‖I ω‖ₑ} := by
  let A := {ω | δ ≤ ‖I ω‖ₑ}
  calc
    _ ≤ ∫⁻ ω, δ + A.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact (min_le_left _ _).trans le_add_self
      · rw [indicator_of_notMem h, add_zero]
        exact (min_le_right _ _).trans (le_of_not_ge h)
    _ ≤ δ + P A := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact add_le_add le_rfl ((lintegral_indicator_const_le A 1).trans_eq (one_mul _))

private theorem mean_of_in_measure [IsProbabilityMeasure P] {J : ℕ → Ω → ℝ}
    (h : TendstoInMeasure P J atTop (fun _ => 0)) :
    Tendsto (fun j => ∫⁻ ω, min 1 ‖J j ω‖ₑ ∂P) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_eNorm] at h
  simp only [sub_zero] at h
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases he : ε = ∞
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hδ := ENNReal.half_pos hε.ne'
  have hδ' : ε / 2 ≠ ∞ := ENNReal.div_ne_top he (by norm_num)
  filter_upwards [(h _ hδ hδ').eventually_le_const hδ] with j hj
  exact (mean_le_level (J j) _).trans ((add_le_add le_rfl hj).trans_eq (ENNReal.add_halves _))

theorem in_measure_of_mean {J : ℕ → Ω → ℝ} (hm : ∀ j, AEMeasurable (J j) P)
    (h : Tendsto (fun j => ∫⁻ ω, min 1 ‖J j ω‖ₑ ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P J atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_eNorm]
  simp only [sub_zero]
  intro ε hε _
  have hδ : 0 < min 1 ε := lt_min zero_lt_one hε
  have hδ' : min 1 ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  refine ENNReal.tendsto_nhds_zero.mpr fun b hb => ?_
  filter_upwards [h.eventually_le_const (ENNReal.mul_pos hb.ne' hδ.ne')] with j hj
  have hm' : AEMeasurable (fun ω => min 1 ‖J j ω‖ₑ) P :=
    aemeasurable_const.min (hm j).eNorm
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hm' hδ.ne' hδ').trans
    ((ENNReal.div_le_iff hδ.ne' hδ').mpr hj))
  intro ω hω
  exact min_le_min (le_refl 1) (show ε ≤ ‖J j ω‖ₑ from hω)

/-- At any fixed level ε, choose one simple test detecting an excess of
the supremum above ε. Where there is no excess the zero test suffices. -/
private theorem select_test {S : Field d Ω} {K : Ω → ℝ}
    (hS : ξ.SimpleField S) (hK : ξ.IsIntegral S K) (H : Field d Ω) (ε : ℝ≥0∞) :
    ∃ F : Field d Ω, ∃ J : Ω → ℝ, ξ.SimpleField F ∧ (∀ z, |F z| ≤ |H z|) ∧
      ξ.IsIntegral F J ∧ (ε < ξ.daniellMean H → ε < ∫⁻ ω, min 1 ‖J ω‖ₑ ∂P) := by
  by_cases h : ε < ξ.daniellMean H
  · simp only [daniellMean, lt_iSup_iff] at h
    obtain ⟨F, hF, hdom, J, hJ, hgt⟩ := h
    exact ⟨F, J, hF, hdom, hJ, fun _ => hgt⟩
  · exact ⟨S-S, K-K, hS.sub hS, fun z => by simp, ξ.linear hS.1 hS.1 hK hK,
      fun he => (h he).elim⟩

/-- Sequential Daniell testing is equivalent to vanishing of the Daniell
mean of the approximation errors. -/
theorem daniell_iff_mean :
    ξ.Daniell H I ↔ ∃ S : ℕ → Field d Ω, (∀ j, ξ.SimpleField (S j)) ∧
      Tendsto (fun j => ξ.daniellMean (H - S j)) atTop (𝓝 0) ∧
      ∃ K : ℕ → Ω → ℝ, (∀ j, ξ.IsIntegral (S j) (K j)) ∧ TendstoInMeasure P K atTop I := by
  let _ := ξ.isProbability
  constructor
  · rintro ⟨S, hS, hseq, K, hK, hlim⟩
    refine ⟨S, hS, ENNReal.tendsto_nhds_zero.mpr ?_, K, hK, hlim⟩
    intro ε hε
    choose F J hF hdom hJ hgt using fun j => select_test (hS j) (hK j) (H - S j) ε
    have h := mean_of_in_measure (hseq F J hF hdom hJ)
    filter_upwards [h.eventually_le_const hε] with j hj
    exact le_of_not_gt fun he => (not_lt_of_ge hj) (hgt j he)
  · rintro ⟨S, hS, hs, hlim⟩
    refine ⟨S, hS, ?_, hlim⟩
    intro F J hF hdom hJ
    have hm (j : ℕ) : AEMeasurable (J j) P :=
      (hJ j).2.aemeasurable (approx_meas (hF j).1 (hJ j).1)
    apply in_measure_of_mean hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) (fun j => integral_mean_le (hF j) (H := H-S j) (hdom j) (hJ j))

end LevyIntegration.Noise
