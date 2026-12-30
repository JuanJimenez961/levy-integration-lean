module

public import LevyIntegration.Gaussian.Separation
public import LevyIntegration.Gaussian.CellRare
public import LevyIntegration.Gaussian.EnergyMean
public import LevyIntegration.Gaussian.MixedReverse
public import LevyIntegration.Gaussian.MixedLaw
public import LevyIntegration.Gaussian.Necessity

@[expose] public section

/-! # The Daniell domain of the mixed Gaussian–jump Lévy basis

First refine space-time partitions with a fixed jump cutoff, then let
the cutoff decrease to zero. This separates the Gaussian energy from
the mixed mean without an independence assumption on random integrands.
The original jump criterion can then be applied to the same approximants.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {σ : ℝ}

namespace GaussianWhite

variable (W : ξ.GaussianWhite)

private theorem energy_at_cutoff (hσ : σ ≠ 0) (hs : ξ.SimpleField H) (m : ℕ) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤
      separationFactor σ * (100 * (W.mixedRule σ).mean H + ξ.errorMass H m) := by
  obtain ⟨D,hd,hf,hD⟩ := hs.2.2
  obtain ⟨M,hM,hr⟩ := rare_events hs m
  choose ε hε he using fun j : ℕ => hs.drift_mesh hf m
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j))
  choose n C hc using fun j : ℕ => exists_cells hd hf (lt_min (hε j)
    (show 0 < ((j:ℝ≥0∞)+1)⁻¹ from ENNReal.inv_pos.mpr (by finiteness)))
  have hmesh j i := (hc j i).trans (min_le_right _ _)
  choose A ha hb hz using fun j i => hr _ ((C j).meas i)
    (ne_top_of_le_ne_top hf (measure_mono ((C j).sub i)))
  choose Y hy using fun j i => W.exists_integral (hs.cell ((C j).meas i)).1
    (hs.cell ((C j).meas i)).finite_energy
  have hrare := cell_rare_limit C hf hd hmesh hs hD hy ha hM hb
  have hl := (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (.inr (separationFactor_finite σ))).add hrare
  rw [mul_zero,zero_add] at hl
  refine pathEnergy_le_of_cells C hf hd hmesh hs hD hy (fun j => ?_) hl
  rw [← add_assoc,← mul_add]
  exact separated_cell_bound hσ hs (C j) m
    (he j (C j) (fun i => (hc j i).trans (min_le_left _ _))) (ha j) (hz j) (hy j)

/-- For a nonzero Gaussian coefficient, the mixed mean controls the
expected capped energy of any predictable field. -/
theorem capped_energy_le_mixed (hσ : σ ≠ 0) (hp : ξ.Predictable H) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤
      (separationFactor σ * 100) * (W.mixedRule σ).mean H := by
  apply capped_energy_transfer (W.mixedRule σ) _ hp
  intro F hs
  have hl := ENNReal.Tendsto.const_mul (hs.error_limit.const_add
    (100 * (W.mixedRule σ).mean F)) (.inr (separationFactor_finite σ))
  rw [add_zero,← mul_assoc] at hl
  exact ge_of_tendsto' hl (W.energy_at_cutoff hσ hs)

theorem mixed_components (hσ : σ ≠ 0) (hp : ξ.Predictable H)
    (hi : (W.mixedRule σ).DaniellIntegrable H) :
    ξ.admissible H ∧ ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ := by
  obtain ⟨S,hs,ht⟩ := hi
  simp only [fun n => (W.mixedRule σ).outerMean_eq (hp.sub (hs n).1)] at ht
  have hc := ENNReal.Tendsto.const_mul (a := separationFactor σ * 100) ht
    (.inr (ENNReal.mul_ne_top (separationFactor_finite σ) (by norm_num)))
  rw [mul_zero] at hc
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => bot_le) (fun n => W.capped_energy_le_mixed hσ (hp.sub (hs n).1))
  exact ⟨W.admissible_of_mixed σ hp hs ht (W.mean_tendsto_of_capped_pathEnergy hl),
    finite_pathEnergy_of_approximation hp hs hl⟩

/-- The original jump and drift terms plus the scaled Gaussian energy.
At zero Gaussian coefficient the energy restriction disappears. -/
theorem mixed_daniell_integrable_iff (σ : ℝ) (hp : ξ.Predictable H) :
    (W.mixedRule σ).DaniellIntegrable H ↔
      ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) +
        ‖σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ := by
  refine ⟨fun hi => ?_,fun he => (W.exists_mixed_scaled σ hp he).choose_spec.integrable⟩
  by_cases hσ : σ = 0
  · subst σ
    obtain ⟨S,hs,ht⟩ := hi
    have ha : ξ.DaniellIntegrable H := by
      refine ⟨S,hs,?_⟩
      simpa only [fun n => (W.mixedRule 0).outerMean_eq (hp.sub (hs n).1),
        fun n => outerMean_eq (hp.sub (hs n).1),W.mixed_zero_mean] using ht
    simpa [admissible,mass] using ha.admissible hp
  obtain ⟨ha,hg⟩ := W.mixed_components hσ hp hi
  filter_upwards [ha,hg] with ω hω hw
  have hm : Measurable (fun y => ξ.characteristic (H (y,ω))) :=
    ξ.measurable_characteristic.comp (hp.measurable.comp measurable_prodMk_right)
  rw [lintegral_add_left hm]
  refine ENNReal.add_ne_top.mpr ⟨hω,?_⟩
  have hc : ‖σ‖ₑ ^ (2:ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
  simp only [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num),
    lintegral_const_mul' _ _ hc]
  exact ENNReal.mul_ne_top hc hw

theorem mixed_daniell_criterion (σ : ℝ) (hp : ξ.Predictable H) :
    (∃ I, (W.mixedRule σ).Extension H I) ↔
      ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) +
        ‖σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ :=
  ⟨fun ⟨_,hi⟩ => (W.mixed_daniell_integrable_iff σ hp).mp hi.integrable,
    W.exists_mixed_scaled σ hp⟩

end GaussianWhite

theorem MixedBasis.daniell_criterion (B : ξ.MixedBasis) (hp : ξ.Predictable H) :
    (∃ I, B.rule.Extension H I) ↔
      ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) +
        ‖B.σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ :=
  B.white.mixed_daniell_criterion B.σ hp

end LevyIntegration.Noise
