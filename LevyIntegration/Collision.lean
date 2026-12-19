module

public import LevyIntegration.CellPartition
public import LevyIntegration.CellSums
public import LevyIntegration.Extension

@[expose] public section

/-!
# Collision probability on small cells

A cell containing at least two points contributes at least one to the
second factorial moment. Summing gives a uniform bound in terms of the
largest cell measure and the total space-time volume.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (ξ : Noise d P)

private theorem collision_positive {B : Set (ST d × ℝ)}
    (hB : MeasurableSet B) (hp : ∀ a ∈ B, 0 < a.1.1) (hf : ξ.intensity B ≠ ∞) :
    P {ω | 1 < ξ.N ω B} ≤ ξ.intensity B ^ 2 := by
  let _ := ξ.isProbability
  have hm : Measurable fun ω => ξ.N ω B := (Measure.measurable_coe hB).comp ξ.measurable
  have he : MeasurableSet {ω | 1 < ξ.N ω B} := measurableSet_lt measurable_const hm
  have h₁ := ξ.mean_count 0 (A := univ) MeasurableSet.univ hB hp hf
  have h₂ := ξ.second_moment_count 0 (A := univ) MeasurableSet.univ hB hp hf
  rw [Measure.restrict_univ, measure_univ, one_mul] at h₁ h₂
  apply ENNReal.le_of_add_le_add_right hf
  rw [← h₂, ← h₁, ← lintegral_indicator_one he, ← lintegral_add_right _ hm]
  apply lintegral_mono_ae
  filter_upwards [ξ.ae_nat_count hB hp hf] with ω hω
  obtain ⟨k, hk⟩ := hω
  by_cases h : ω ∈ {ω | 1 < ξ.N ω B}
  · rw [indicator_of_mem h, Pi.one_apply, hk]
    change 1 < ξ.N ω B at h
    rw [hk] at h
    have h' : 1 < k := by exact_mod_cast h
    have h'' : 1 + k ≤ k ^ 2 := by nlinarith
    exact_mod_cast h''
  · rw [indicator_of_notMem h, zero_add, hk]
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k

/-- The count can ignore nonpositive times, even for sets containing them. -/
theorem collision_probability {B : Set (ST d × ℝ)}
    (hB : MeasurableSet B) (hf : ξ.intensity B ≠ ∞) :
    P {ω | 1 < ξ.N ω B} ≤ ξ.intensity B ^ 2 := by
  let S := {a : ST d × ℝ | a.1.1 ≤ 0}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.comp measurable_fst)
    measurable_const
  have he : P {ω | 1 < ξ.N ω B} = P {ω | 1 < ξ.N ω (B \ S)} := by
    apply measure_congr
    filter_upwards [ξ.positiveTimes] with ω hω
    have h : ξ.N ω S = 0 := hω
    simp only [measure_sdiff_null h]
  have hle : ξ.intensity (B \ S) ≤ ξ.intensity B := measure_mono sdiff_subset
  rw [he]
  exact (ξ.collision_positive (hB.diff hS) (fun a ha => lt_of_not_ge ha.2)
    (ne_top_of_le_ne_top hf hle)).trans (pow_le_pow_left' hle 2)

/-- For any fixed set of marks of finite measure, the probability of any
collision can be made as small as desired by refining the cells. -/
theorem collision_control {D : Set (ST d)} (_hD : MeasurableSet D)
    (hf : base d D ≠ ∞) {B : Set ℝ} (hb : MeasurableSet B) (hbfin : ξ.ν B ≠ ∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ {n : ℕ} (C : CellPartition D n),
      (∀ i, base d (C.cell i) ≤ ε) → P {ω | ∃ i, 1 < ξ.N ω (C.cell i ×ˢ B)} ≤ δ := by
  let _ := ξ.sigmaFinite
  let ε := δ / (base d D * ξ.ν B ^ 2)
  refine ⟨ε, ENNReal.div_pos hδ.ne' (ENNReal.mul_ne_top hf (ENNReal.pow_ne_top hbfin)), ?_⟩
  intro n C hC
  rw [ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ε * (base d (C.cell i) * ξ.ν B ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hm : ξ.intensity (C.cell i ×ˢ B) = base d (C.cell i) * ξ.ν B :=
        Measure.prod_prod _ _
      have hfin := ENNReal.mul_ne_top (ne_top_of_le_ne_top hf (measure_mono (C.sub i))) hbfin
      refine (ξ.collision_probability ((C.meas i).prod hb) (hm.trans_ne hfin)).trans ?_
      rw [hm, mul_pow, pow_two (base d (C.cell i)), mul_assoc]
      exact mul_le_mul' (hC i) le_rfl
    _ = ε * (base d D * ξ.ν B ^ 2) := by rw [← Finset.mul_sum, ← Finset.sum_mul, C.sum_measure]
    _ ≤ δ := ENNReal.mul_le_of_le_div le_rfl

end LevyIntegration.Noise
