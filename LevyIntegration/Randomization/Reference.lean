module

public import LevyIntegration.Source.Triplet
public import LevyIntegration.Marked.Sample
public import Mathlib.Probability.Kernel.Representation

@[expose] public section

/-! # A single Lévy measure carrying countably many uniform samples -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

namespace Randomization

/-- The nth block lies between two and three times 2⁻ⁿ. -/
def encode (a : ℕ × unitInterval) : ℝ := (2 + (a.2:ℝ)) * (2⁻¹:ℝ)^a.1

theorem encode_measurable : Measurable encode := by
  unfold encode
  fun_prop

theorem encode_positive (a : ℕ × unitInterval) : 0 < encode a := by
  have := a.2.property.1
  unfold encode
  positivity

theorem encode_lt {a b : ℕ × unitInterval} (h : a.1 < b.1) : encode b < encode a := by
  have hl := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    (Nat.succ_le_of_lt h)
  have hp : 0 < (2⁻¹:ℝ)^a.1 := by positivity
  have hq : 0 ≤ (2⁻¹:ℝ)^b.1 := by positivity
  rw [pow_succ] at hl
  unfold encode
  nlinarith [a.2.property.1, b.2.property.2]

theorem encode_embedding : MeasurableEmbedding encode := by
  apply encode_measurable.measurableEmbedding
  rintro ⟨n,u⟩ ⟨j,v⟩ h
  have hn : n = j := le_antisymm
    (le_of_not_gt fun hj => (encode_lt (a := (j,v)) (b := (n,u)) hj).ne h)
    (le_of_not_gt fun hj => (encode_lt (a := (n,u)) (b := (j,v)) hj).ne h.symm)
  subst j
  simp only [encode] at h
  have he : u = v := Subtype.ext (add_left_cancel (mul_right_cancel₀ (by positivity) h))
  rw [he]

/-- Each block has mass one, with the blocks accumulating at zero. -/
def reference : Measure ℝ :=
  Measure.sum (fun n : ℕ => volume.map (fun u : unitInterval => encode (n,u)))

theorem reference_apply (hs : MeasurableSet s) :
    reference s = ∑' n : ℕ, volume {u : unitInterval | encode (n,u) ∈ s} := by
  rw [reference,Measure.sum_apply _ hs]
  exact tsum_congr fun n => Measure.map_apply (encode_measurable.comp measurable_prodMk_left) hs

theorem reference_zero : reference {0} = 0 := by
  rw [reference_apply (measurableSet_singleton _)]
  simp [ne_of_gt (encode_positive _)]

theorem block_bound (n : ℕ) (u : unitInterval) :
    cutSquare (encode (n,u)) ≤ 3 * (2⁻¹:ℝ≥0∞) ^ n := by
  rw [cutSquare,ENNReal.rpow_two,sq]
  refine le_trans (mul_le_mul' (min_le_left _ _) (min_le_right _ _)) ?_
  rw [one_mul,Real.eNorm_of_nonneg (encode_positive _).le]
  have h : encode (n,u) ≤ 3 * (2⁻¹:ℝ)^n := by
    exact mul_le_mul_of_nonneg_right (by linarith [u.property.2]) (by positivity)
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

theorem reference_levy : jumpMoment reference 2 1 ≠ ∞ := by
  change (∫⁻ z, cutSquare z ∂reference) ≠ ∞
  rw [reference,lintegral_sum_measure]
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, 3 * (2⁻¹:ℝ≥0∞)^n) ?_ ?_
  · rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    norm_num
  refine tsum_le_tsum fun n => ?_
  rw [lintegral_map cutSquare_meas (g := fun u => encode (n,u))
    (encode_measurable.comp measurable_prodMk_left)]
  simpa using (lintegral_mono (μ := (volume : Measure unitInterval)) (g := fun _ =>
    3 * (2⁻¹:ℝ≥0∞)^n) (fun u => block_bound n u))

def driver : Source.Triplet := ⟨0,1,reference,reference_zero,reference_levy⟩

instance : SigmaFinite reference :=
  Source.sigmaFinite_of_jumpMoment reference_zero reference_levy

end Randomization
end LevyIntegration
