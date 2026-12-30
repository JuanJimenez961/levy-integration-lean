module

public import LevyIntegration.Pair.Matrix
import all LevyIntegration.Gaussian.Mixed

@[expose] public section

/-! # Gradient integrals with a common predictable weight -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {H' G' : Field d Ω}
variable {W : ξ.GaussianWhite} {B : ξ.MixedBasis}

namespace GaussianWhite

variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable {L : ι → Field d Ω} {U Z : ι → ℝ≥0 → Ω → ℝ}

theorem pair_finset_sum {K : ι → Ω → ℝ} (s : Finset ι)
    (h : ∀ i, W.PairIntegral (F i) (L i) (K i)) :
    W.PairIntegral (∑ i ∈ s, F i) (∑ i ∈ s, L i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.pair_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [Fintype ι] {f w : (ι → ℝ) → ℝ}

theorem PairProcess.firstOrder (hx : W.PairProcess H G X)
    (ha : ∀ i, Adapted ξ.F (V i)) (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω))
    (hw : Continuous w) (hT : 0 < T) :
    ∃ I, W.PairIntegral (upTo T.toNNReal (leftWeight d V w * H))
      (upTo T.toNNReal (leftWeight d V w * G)) I ∧
      TendstoInMeasure P (weightedSums T V w X) atTop I := by
  obtain ⟨J,Z,hj,hz,_,rfl⟩ := hx.components
  obtain ⟨A,ha',ht⟩ := ξ.jump_laws.firstOrder hx.jumpField (X := J)
    (fun t => ⟨hx.jumpField.upTo t,hj t⟩) ha hc hw hT
  obtain ⟨B,hb,ht'⟩ := W.laws.firstOrder hx.gaussianField hz.value ha hc hw hT
  refine ⟨A+B,⟨A,B,ha',hb,rfl⟩,?_⟩
  have hsum : weightedSums T V w (J+Z) =
      fun n => weightedSums T V w J n + weightedSums T V w Z n := by
    funext n
    simp only [weightedSums,Pi.add_apply,add_sub_add_comm,mul_add,Finset.sum_add_distrib]
  rw [hsum]
  simpa only [one_mul,Pi.add_def] using probability_sum 1 ht ht'

theorem pair_gradient (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω))
    (hf : ContDiff ℝ 1 f) (hT : 0 < T) :
    ∃ I, W.PairIntegral (upTo T.toNNReal (gradientField V f F))
        (upTo T.toNNReal (gradientField V f L)) I ∧
      TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop I := by
  classical
  have ha (i) := (hv i).adapted
  have hc := ae_all_iff.mpr fun i => (hv i).cadlag (hr i)
  choose J hj ht using fun i => (hv i).firstOrder ha hc (derivativeEntry_continuous hf i) hT
  refine ⟨∑ i, J i,?_,?_⟩
  · have he (K : ι → Field d Ω) : upTo T.toNNReal (gradientField V f K) =
        ∑ i, upTo T.toNNReal (leftWeight d V (derivativeEntry f i) * K i) := by
      rw [gradientField_sum]
      funext z
      simp only [upTo,indicator,Finset.sum_apply]
      split <;> simp
    rw [he,he]
    exact pair_finset_sum _ hj
  · rw [funext (gradientSums_eq T V f)]
    exact limit_finset_sum _ ht

end GaussianWhite
end LevyIntegration.Noise
