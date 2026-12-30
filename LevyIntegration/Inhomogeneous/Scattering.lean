module

public import LevyIntegration.Inhomogeneous.Joint
public import LevyIntegration.Inhomogeneous.Exponent
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-! # Independent scattering on essentially disjoint supports -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ξ.ν}
open WithLp

variable {ι : Type*} {F : ι → ST d → ℝ} {U : ι → Ω → ℝ}

theorem integrated_charFun (hi : (L.model W).IsIntegral (deterministic f) I)
    (hf : Measurable f) (u : ℝ) :
    MeasureTheory.charFun (P.map I) u =
      Complex.exp (∫ y, L.exponent y (u*f y) ∂base d) := by
  let _ := ξ.sigmaFinite
  rw [charFun hi hf,(((L.admissible_iff W).mp hi.admissible).exponent_integral hf u).2]

theorem integrated_charFun_pi [Fintype ι]
    (h : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i)) (hm : ∀ i, Measurable (F i))
    (a : EuclideanSpace ℝ ι) :
    MeasureTheory.charFun (P.map (fun ω => toLp 2 (U · ω))) a =
      Complex.exp (∫ y, L.exponent y (∑ i, a i * F i y) ∂base d) := by
  let _ := ξ.sigmaFinite
  have ha := (L.admissible_iff W).mp (weighted_sum h a).admissible
  rw [charFun_pi h hm,(ha.exponent_integral (by fun_prop) 1).2]
  simp only [one_mul]

private theorem independent_finite [Fintype ι]
    (h : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i))
    (hm : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ᵐ y ∂base d, F i y = 0 ∨ F j y = 0) :
    iIndepFun U P := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  apply (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) (fun i => (h i).measurable)).mpr
  intro a
  rw [integrated_charFun_pi h hm]
  simp_rw [fun i => integrated_charFun (h i) (hm i)]
  have hi (i) (_ : i ∈ Finset.univ) :=
    (((L.admissible_iff W).mp (h i).admissible).exponent_integral (hm i) (a i)).1
  rw [← Complex.exp_sum,← integral_finsetSum _ hi]
  congr 1
  apply integral_congr_ae
  have he : ∀ᵐ y ∂base d, ∀ i j, i ≠ j → F i y = 0 ∨ F j y = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases e : i = j
      · simp [e]
      exact (hd i j e).mono fun _ h _ => h
  filter_upwards [he] with y hy
  by_cases hn : ∃ i, F i y ≠ 0
  · obtain ⟨i,hi⟩ := hn
    have h0 (j : ι) (hj : j ≠ i) : F j y = 0 := (hy j i hj).resolve_right hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [h0 j hj]),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [h0 j hj])]
  push Not at hn
  simp [hn]

/-- Arbitrary index sets are allowed. Pairwise disjointness can fail on
different null sets for different pairs. -/
theorem independently_scattered
    (h : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i))
    (hm : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ᵐ y ∂base d, F i y = 0 ∨ F j y = 0) :
    iIndepFun U P := by
  rw [iIndepFun_iff_finset]
  exact fun s => independent_finite (F := fun i : s => F i) (fun i => h i) (fun i => hm i)
    (fun i j hij => hd i j (fun e => hij (Subtype.ext e)))

end LevyKernel
end LevyIntegration
