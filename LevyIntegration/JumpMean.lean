module

public import LevyIntegration.CutoffError
public import LevyIntegration.SignMean
public import LevyIntegration.Collision
public import LevyIntegration.OnePerCell
public import LevyIntegration.CellDrift
public import LevyIntegration.CapTriangle
public import LevyIntegration.SampleFatou
public import LevyIntegration.DominatedMean

@[expose] public section

/-! # A bound for the observed jumps in terms of the Daniell mean -/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {n : ℕ} {D : Set (ST d)}


namespace Noise

/-- Fix the jump cutoff first. A sufficiently fine deterministic partition
makes multiple retained points unlikely and the squared drift negligible. -/
theorem SimpleField.retained_mean (hH : ξ.SimpleField H) (j : ℕ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    (∫⁻ ω, min 1 (∫⁻ a, min 1 (‖retain (jump H) j ω a‖ₑ ^ (2:ℕ)) ∂ξ.N ω) ∂P)
      ≤ δ + 4 * (100 * ξ.daniellMean H + ξ.errorMass H j + δ) := by
  let _ := ξ.isProbability
  obtain ⟨D,hD,hf,hs⟩ := hH.2.2
  obtain ⟨B,hB,hbf,he⟩ := hH.retained_cells hs j
  obtain ⟨r,hr,hc⟩ := ξ.collision_control hD hf hB hbf hδ
  obtain ⟨s,hs',hd⟩ := hH.drift_mesh hf j hδ
  obtain ⟨n,C,hm⟩ := exists_cells hD hf (lt_min hr hs')
  have hcol := hc C (fun i => (hm i).trans (min_le_left _ _))
  have hdrift := hd C (fun i => (hm i).trans (min_le_right _ _))
  let E := {ω | ∃ i, 1 < ξ.N ω (C.cell i ×ˢ B)}
  have hE : MeasurableSet E := by
    unfold E
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      ((Measure.measurable_coe ((C.meas i).prod hB)).comp ξ.measurable)
  let F := fun i => (Prod.fst ⁻¹' C.cell i).indicator H
  have hF : ∀ i, ξ.SimpleField (F i) := fun i => hH.cell (C.meas i)
  choose X hmX hi using fun i => integral_exists_measurable (hF i).1 (hF i).admissible
  let A := fun i => ξ.approx (F i) j
  let Y := fun i ω => ∫ a, retain (jump (F i)) j ω a ∂ξ.N ω
  let T := fun ω => min 1 (∑ i, min 1 (‖X i ω‖ₑ ^ (2:ℕ)))
  let W := fun ω => ∑ i, ‖A i ω - X i ω‖ₑ ^ (2:ℕ)
  have hT : AEMeasurable T P :=
    aemeasurable_const.min (Finset.aemeasurable_fun_sum _
      (fun i _ => aemeasurable_const.min ((hmX i).eNorm.pow_const (2:ℕ))))
  calc
    _ ≤ ∫⁻ ω, E.indicator (fun _ => (1:ℝ≥0∞)) ω + 4 * (T ω + W ω + δ) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [he C] with ω hω
      by_cases h : ω ∈ E
      · rw [indicator_of_mem h]
        exact (min_le_left _ _).trans le_self_add
      rw [indicator_of_notMem h, zero_add, hω h]
      exact (cap_partition_le (fun i => X i ω) (fun i => A i ω) (fun i => Y i ω)).trans
        (mul_le_mul' le_rfl (add_le_add le_rfl (hdrift ω)))
    _ ≤ _ := by
      rw [lintegral_add_left (measurable_const.indicator hE), lintegral_indicator_const hE,
        one_mul, lintegral_const_mul' _ _ (show (4:ℝ≥0∞) ≠ ∞ by norm_num),
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_add_left' hT]
      exact add_le_add hcol (mul_le_mul' le_rfl (add_le_add (add_le_add
        (cell_mean_le C hH X hi) (hH.cell_error C X hmX hi j)) le_rfl))

end Noise


private theorem retain_le_of_le {i j : ℕ} (h : i ≤ j) (x : ℝ) :
    ‖above i x‖ₑ ≤ ‖above j x‖ₑ := by
  unfold above
  by_cases hx : 1 / ((i:ℝ)+1) < |x|
  · rw [ite_eq_left hx, ite_eq_left (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)) hx)]
  · rw [ite_eq_right hx, eNorm_zero]
    exact zero_le

/-- First remove the cutoff for a simple integrand. For a fixed index i,
use the estimate at every finer cutoff j and pass to the limit in j. -/
theorem Noise.SimpleField.sample_mean (hH : ξ.SimpleField H) :
    (∫⁻ ω, min 1 (∫⁻ a, sampled H ω a ∂ξ.N ω) ∂P) ≤ 400 * ξ.daniellMean H := by
  refine ξ.retained_fatou hH.1 (fun i => ?_)
  have ht := ENNReal.tendsto_inv_nat_nhds_zero
  have hc := ht.add (ENNReal.Tendsto.const_mul (a := 4)
    ((hH.error_limit.const_add (100 * ξ.daniellMean H)).add ht) (.inr (by norm_num)))
  rw [add_zero,add_zero,zero_add,← mul_assoc,show (4:ℝ≥0∞) * 100 = 400 by norm_num] at hc
  refine ge_of_tendsto hc ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  refine le_trans (lintegral_mono fun ω => ?_)
    (hH.retained_mean j (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j)))
  exact min_le_min le_rfl (lintegral_mono fun a => min_le_min le_rfl
    (pow_le_pow_left₀ (by positivity) (retain_le_of_le hj _) 2))

/-- The estimate holds without any a priori integrability of the characteristic. -/
theorem Noise.sample_mean (hH : ξ.Predictable H) :
    (∫⁻ ω, min 1 (∫⁻ a, sampled H ω a ∂ξ.N ω) ∂P) ≤ 400 * ξ.daniellMean H := by
  obtain ⟨S,hs,hb,_,ht⟩ := ξ.simple_dominated hH
  exact ξ.sample_fatou (fun j => (hs j).1) ht (fun j =>
    (hs j).sample_mean.trans (mul_le_mul' le_rfl (ξ.daniellMean_mono (hb j))))

end LevyIntegration
