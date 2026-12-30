module

public import LevyIntegration.Randomization.Reference
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! # Split a pointwise finite kernel into unit blocks -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

namespace Randomization

variable (κ : Kernel α ℝ)

/-- The number of blocks can vary measurably with the parameter.
One extra block avoids division by zero even for the zero measure. -/
def count (x : α) : ℕ := ⌈(κ x univ).toReal⌉₊ + 1

theorem count_measurable : Measurable (count κ) :=
  (κ.measurable_coe MeasurableSet.univ).ennreal_toReal.nat_ceil.add measurable_const

theorem count_bound (x : α) (h : κ x univ ≠ ∞) : κ x univ ≤ (count κ x : ℝ≥0∞) := by
  have ht := ENNReal.ofReal_le_ofReal (Nat.le_ceil (κ x univ).toReal)
  rw [ENNReal.ofReal_toReal h,ENNReal.ofReal_natCast] at ht
  simpa [count] using ht.trans (le_self_add (b := (1:ℝ≥0∞)))

def weight (j : ℕ) (x : α) : ℝ≥0∞ :=
  if j < count κ x then (count κ x : ℝ≥0∞)⁻¹ else 0

theorem weight_measurable (j : ℕ) : Measurable (weight κ j) :=
  (Measurable.of_discrete (f := fun n : ℕ => if j < n then (n : ℝ≥0∞)⁻¹ else 0)).comp
    (count_measurable κ)

def block (j : ℕ) : Kernel α ℝ where
  toFun x := weight κ j x • κ x + (1 - weight κ j x * κ x univ) • Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact ((weight_measurable κ j).mul (κ.measurable_coe hs)).add
      ((measurable_const.sub ((weight_measurable κ j).mul
        (κ.measurable_coe MeasurableSet.univ))).mul measurable_const)

theorem block_markov (hf : ∀ x, κ x univ ≠ ∞) (j : ℕ) : IsMarkovKernel (block κ j) := by
  refine ⟨fun x => ⟨?_⟩⟩
  change (weight κ j x • κ x + (1 - weight κ j x * κ x univ) • Measure.dirac (0:ℝ)) univ = 1
  simp only [add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  apply add_tsub_cancel_of_le
  unfold weight
  split
  · exact (mul_le_mul_right (count_bound κ x (hf x)) _).trans (ENNReal.inv_mul_le_one _)
  simp

theorem block_sum (x : α) (hz : 0 ∉ s) :
    ∑' j, block κ j x s = κ x s := by
  have he (j : ℕ) : block κ j x s = weight κ j x * κ x s := by
    change (weight κ j x • κ x + (1 - weight κ j x * κ x univ) • Measure.dirac (0:ℝ)) s = _
    simp [Measure.dirac_apply,hz]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right,tsum_eq_sum (s := Finset.range (count κ x))
    (fun j hj => by simp [weight,Finset.mem_range.not.mp hj])]
  rw [Finset.sum_congr (f := fun j => weight κ j x) rfl (g := fun _ => (count κ x : ℝ≥0∞)⁻¹)
    (fun _ hi => by simp [weight,Finset.mem_range.mp hi]),Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,ENNReal.mul_inv_cancel (by simp [count]) (by finiteness),one_mul]

variable (κs : ℕ → Kernel α ℝ)

def unitBlock (n : ℕ) : Kernel α ℝ :=
  block (κs (Nat.unpair n).1) (Nat.unpair n).2

theorem unitBlock_markov (h : ∀ n x, κs n x univ ≠ ∞) (n : ℕ) : IsMarkovKernel (unitBlock κs n) :=
  block_markov _ (h _) _

theorem sum_unitBlock (x : α) (hz : 0 ∉ s) :
    ∑' n, unitBlock κs n x s = ∑' i, κs i x s := by
  rw [← Nat.pairEquiv.tsum_eq (fun n => unitBlock κs n x s)]
  have h (ij : ℕ × ℕ) : unitBlock κs (Nat.pairEquiv ij) x s =
      block (κs ij.1) ij.2 x s := by
    rw [unitBlock,show Nat.unpair (Nat.pairEquiv ij) = ij from Nat.pairEquiv.symm_apply_apply ij]
  simp_rw [h]
  rw [tsum_prod (f := fun i j => block (κs i) j x s)]
  simp_rw [fun i => block_sum (κs i) x hz]

theorem combine_measurable {F : ℕ → α → unitInterval → ℝ}
    (hf : ∀ n, Measurable (uncurry (F n))) {v : ℝ → ℕ × unitInterval}
    (hv : Measurable v) :
    Measurable (uncurry (fun x z => F (v z).1 x (v z).2)) := by
  let g := fun p : ℕ × (α × unitInterval) => F p.1 p.2.1 p.2.2
  have hm : Measurable g := measurable_from_prod_countable_right hf
  have hd : Measurable (fun p : α × ℝ => v p.2) := hv.comp measurable_snd
  exact hm.comp (hd.fst.prodMk (measurable_fst.prodMk hd.snd))

end Randomization
end LevyIntegration
