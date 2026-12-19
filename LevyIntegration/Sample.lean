module

public import LevyIntegration.Compensation
public import LevyIntegration.Characteristic
public import LevyIntegration.Stopping

@[expose] public section

/-!
# Sample-wise summability of the truncated second moment
-/
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}

omit [MeasurableSpace Ω] in
/-- No terminal time is needed for the pathwise stopping bound. -/
theorem stopped_mass_all (A : ST d × Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    (∫⁻ y in {y | (y,ω) ∈ beforeLevel A n}, A (y,ω) ∂base d) ≤ n := by
  let E : ℕ → Set (ST d) := fun i => {y | y.1 < (i:ℝ)}
  have hu : (⋃ i, E i) = univ := eq_univ_of_forall fun y =>
    mem_iUnion.mpr (exists_nat_gt y.1)
  have hd : Monotone E := fun i j hij y h => lt_of_lt_of_le (show y.1 < (i:ℝ) from h) (Nat.cast_le.mpr hij)
  have h : (∫⁻ y in ⋃ i, E i, A (y,ω) ∂(base d).restrict
      {y | (y,ω) ∈ beforeLevel A n}) ≤ n := by
    rw [setLIntegral_iUnion_of_directed _ hd.directed_le]
    refine iSup_le fun i => ?_
    rw [Measure.restrict_comm (show MeasurableSet (E i) from
      measurableSet_lt measurable_fst measurable_const)]
    exact stopped_mass A n i ω
  simpa only [hu, Measure.restrict_univ] using h

def sampled (H : Field d Ω) (ω : Ω) (a : ST d × ℝ) :=
  (min 1 ‖H (a.1,ω)*a.2‖ₑ) ^ (2:ℝ)

/-- Compensation controls the random sum when the characteristic has a
deterministic bound. The upper bound is only required almost surely. -/
theorem Noise.sampled_finite_of_bound (hH : ξ.Predictable H) (n : ℕ)
    (hbound : ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d) ≤ n) :
    ∀ᵐ ω ∂P, (∫⁻ a, sampled H ω a ∂ξ.N ω) ≠ ∞ := by
  let _ := ξ.sigmaFinite
  let _ := ξ.isProbability
  have hm : ξ.MarkedPredictable (sampled H) :=
    hH.marked (g := fun z => (min 1 ‖z.1*z.2‖ₑ) ^ (2:ℝ)) (by fun_prop)
  suffices hi : (∫⁻ ω, ∫⁻ a, sampled H ω a ∂ξ.N ω ∂P) ≠ ∞ from
    (ae_lt_top' hm.aemeasurable hi).mono fun _ h => h.ne
  rw [ξ.compensation hm]
  refine ne_top_of_le_ne_top (show (∫⁻ _ : Ω, (n:ℝ≥0∞) ∂P) ≠ ∞ by simp) (lintegral_mono_ae ?_)
  filter_upwards [hbound] with ω hω
  have hm' : Measurable (sampled H ω) := by
    have hmH : Measurable (fun a : ST d × ℝ => H (a.1,ω)) :=
      hH.measurable.comp (measurable_fst.prodMk measurable_const)
    unfold sampled
    exact (measurable_const.min (hmH.mul measurable_snd).eNorm).pow_const _
  unfold Noise.intensity
  rw [lintegral_prod _ hm'.aemeasurable]
  exact le_trans (lintegral_mono fun y => show scaledMoment ξ.ν 2 (H (y,ω)) ≤
    ξ.characteristic (H (y,ω)) from le_add_self) hω

theorem Noise.characteristic_zero (ξ : Noise d P) : ξ.characteristic 0 = 0 := by
  have hc : χ 0 = 0 := by simp [χ]
  simp [Noise.characteristic, Noise.drift, hc, scaledMoment, ENNReal.zero_rpow_of_pos
    (show (0:ℝ) < 2 by norm_num)]

/-- Localize at a deterministic mass, apply compensation, then remove the
localization on the single event on which the total mass is finite. -/
theorem Noise.sampled_finite_of_stop (hH : ξ.Predictable H) (ha : ξ.admissible H)
    (hs : ∀ n : ℕ, ξ.Predictable ((beforeLevel (ξ.characteristic ∘ H) n).indicator H)) :
    ∀ᵐ ω ∂P, (∫⁻ a, sampled H ω a ∂ξ.N ω) ≠ ∞ := by
  let A := ξ.characteristic ∘ H
  let W := fun n : ℕ => (beforeLevel A n).indicator H
  have hA : Measurable A := ξ.measurable_characteristic.comp hH.measurable
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, (∫⁻ a, sampled (W n) ω a ∂ξ.N ω) ≠ ∞ := by
    intro n
    refine Noise.sampled_finite_of_bound (hs n) n (ae_of_all _ fun ω => ?_)
    have hm : MeasurableSet {y | (y,ω) ∈ beforeLevel A n} :=
      (measurable_beforeLevel hA n).preimage (measurable_id.prodMk measurable_const)
    have hb := stopped_mass_all A n ω
    rw [← lintegral_indicator hm] at hb
    refine le_trans (lintegral_mono fun y => ?_) hb
    unfold W
    by_cases hy : (y,ω) ∈ beforeLevel A n
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (y,ω) ∈ beforeLevel A n} from hy)]
      exact le_rfl
    · rw [indicator_of_notMem hy, ξ.characteristic_zero]
      exact bot_le
  filter_upwards [ha, ae_all_iff.mpr h] with ω hω hj
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω
  have hG : ∀ y : ST d, (y,ω) ∈ beforeLevel A n := by
    intro y
    obtain ⟨r, hr⟩ := exists_rat_gt y.1
    exact ⟨r, hr, lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hn⟩
  have hw : sampled H ω = sampled (W n) ω := by
    funext a
    simp only [sampled, W, indicator_of_mem (hG _)]
  rw [hw]
  exact hj n

end LevyIntegration
