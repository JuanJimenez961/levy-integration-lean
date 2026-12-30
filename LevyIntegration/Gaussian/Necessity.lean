module

public import LevyIntegration.Gaussian.LocalValues
public import LevyIntegration.Gaussian.CellBound
public import LevyIntegration.DominatedMean

@[expose] public section

/-! # Necessity of the Gaussian square-energy condition -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H S : Field d Ω} {I : Ω → ℝ} {κ : Space d → ℝ}
    (W : ξ.GaussianWhite)

namespace GaussianWhite

theorem capped_energy_transfer (D : ξ.SimpleRule) {K : ℝ≥0∞}
    (h : ∀ F, ξ.SimpleField F → (∫⁻ ω, min 1 (pathEnergy F ω) ∂P) ≤ K * D.mean F)
    (hp : ξ.Predictable H) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤ K * D.mean H := by
  obtain ⟨F,hF,hb,_,ht⟩ := ξ.simple_dominated hp
  let L := fun n ω => min 1 (pathEnergy (F n) ω)
  have hm (n) : Measurable (L n) := measurable_const.min (measurable_pathEnergy (hF n).1)
  calc
    _ ≤ ∫⁻ ω, liminf (fun n => L n ω) atTop ∂P := by
      apply lintegral_mono
      intro ω
      have h : pathEnergy H ω ≤ liminf (fun n => pathEnergy (F n) ω) atTop := by
        have hmeas n : Measurable (fun y => energyDensity (F n) (y,ω)) :=
          ((hF n).1.measurable.comp measurable_prodMk_right).eNorm.pow_const (2:ℝ)
        refine le_trans ?_ (lintegral_liminf_le hmeas)
        exact lintegral_mono fun y => ((ht (y,ω)).eNorm.ennrpow_const (2:ℝ)).liminf_eq.ge
      exact (min_le_min le_rfl h).trans_eq (inf_liminf (1:ℝ≥0∞))
    _ ≤ liminf (fun n => ∫⁻ ω, L n ω ∂P) atTop := lintegral_liminf_le hm
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall fun n =>
      (h _ (hF n)).trans (mul_le_mul' le_rfl (D.mean_mono (hb n)))).frequently

theorem capped_pathEnergy_le_mean (hp : ξ.Predictable H) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤ 100 * W.rule.mean H :=
  capped_energy_transfer W.rule (fun _ hs => pathEnergy_le_mean hs) hp

theorem infinite_energy_le_capped (hp : ξ.Predictable H) (hs : ξ.SimpleField S) :
    P {ω | pathEnergy H ω = ∞} ≤ ∫⁻ ω, min 1 (pathEnergy (H-S) ω) ∂P := by
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min (measurable_pathEnergy (hp.sub hs.1))
  have h := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
  rw [one_mul] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω
  change 1 ≤ min 1 (pathEnergy (H-S) ω)
  rw [pathEnergy_infinite_sub_simple hs (show pathEnergy H ω = ∞ from hω),min_eq_left le_top]

theorem finite_pathEnergy_of_approximation (hp : ξ.Predictable H)
    {F : ℕ → Field d Ω} (hF : ∀ n, ξ.SimpleField (F n))
    (ht : Tendsto (fun n => ∫⁻ ω, min 1 (pathEnergy (H-F n) ω) ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ := by
  have h := ge_of_tendsto' ht (fun n => infinite_energy_le_capped hp (hF n))
  simpa only [ae_iff, ne_eq, not_not] using (nonpos_iff_eq_zero.mp h)

theorem finite_pathEnergy_of_integrable (hp : ξ.Predictable H) (hi : W.rule.DaniellIntegrable H) :
    ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ := by
  obtain ⟨F,hF,ht⟩ := hi
  simp only [fun n => W.rule.outerMean_eq (hp.sub (hF n).1)] at ht
  have hc := ENNReal.Tendsto.const_mul (a := 100) ht (.inr (by norm_num))
  rw [mul_zero] at hc
  exact finite_pathEnergy_of_approximation hp hF
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le)
      (fun n => W.capped_pathEnergy_le_mean (hp.sub (hF n).1)))

theorem finite_pathEnergy_of_extension (hp : ξ.Predictable H) (hi : W.rule.Extension H I) :
    ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ :=
  W.finite_pathEnergy_of_integrable hp hi.integrable

theorem daniell_integrable_iff (hp : ξ.Predictable H) :
    W.rule.DaniellIntegrable H ↔ ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ :=
  ⟨W.finite_pathEnergy_of_integrable hp,fun he =>
    (W.extension_of_finite_pathEnergy hp he).choose_spec.integrable⟩

/-- The Gaussian Daniell domain is precisely the predictable fields with
almost surely finite space-time energy. -/
theorem daniell_criterion (hp : ξ.Predictable H) :
    (∃ I, W.rule.Extension H I) ↔ ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ :=
  ⟨fun ⟨_,hi⟩ => W.finite_pathEnergy_of_extension hp hi,W.extension_of_finite_pathEnergy hp⟩

theorem daniell_iff_local (hp : ξ.Predictable H) :
    W.rule.Extension H I ↔ W.LocalIntegral H I :=
  ⟨fun hi => W.local_of_extension hp (W.finite_pathEnergy_of_extension hp hi) hi,
    LocalIntegral.extension⟩

theorem colored_extension_iff_local (hk : Measurable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) :
    W.rule.Extension (color κ H) I ↔ W.LocalColoredIntegral κ H I :=
  ⟨fun hi => ⟨hk,hp,hc,(W.daniell_iff_local (hp.color hk)).mp hi⟩,
    LocalColoredIntegral.extension⟩

/-- The exact criterion for a spatial convolution kernel. -/
theorem colored_daniell_criterion (hk : Measurable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) :
    (∃ I, W.LocalColoredIntegral κ H I) ↔ ∀ᵐ ω ∂P, pathEnergy (color κ H) ω ≠ ∞ :=
  ⟨fun ⟨_,hi⟩ => hi.value.finite,W.exists_local_colored hk hp hc⟩

end GaussianWhite
end LevyIntegration.Noise
