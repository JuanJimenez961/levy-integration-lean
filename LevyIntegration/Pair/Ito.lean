module

public import LevyIntegration.Pair.Gradient
public import LevyIntegration.Calculus.White

@[expose] public section

/-! # Itô formula for jump and Gaussian fields with different spatial profiles -/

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
variable [Fintype ι] {f : (ι → ℝ) → ℝ}

theorem pair_gradient_finite (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 1 f) :
    ξ.LocallyAdmissible (gradientField V f F) ∧ LocallyFiniteEnergy (gradientField V f L) P := by
  have hv' (t : ℝ≥0) : ∃ I, W.PairIntegral (upTo t (gradientField V f F))
      (upTo t (gradientField V f L)) I := by
    rcases (show 0 ≤ t from bot_le).eq_or_lt with he|ht
    · subst t
      rw [upTo_initial,upTo_initial]
      exact ⟨_,W.pair_zero⟩
    obtain ⟨I,hi,_⟩ := pair_gradient hv hr hf (T := t) ht
    rw [Real.toNNReal_coe] at hi
    exact ⟨I,hi⟩
  choose I hi using hv'
  exact ⟨fun t => (hi t).finite.1, fun t => (hi t).finite.2⟩

variable [DecidableEq ι] {R : ℝ≥0 → Ω → ℝ}

theorem pair_ito_process (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f)
    (hz : W.PairProcess (gradientField V f F) (gradientField V f L) R)
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => R t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      HessianIntegrable (vectorPath V ω) f (covariationDensity L ω) t ∧
      ChangeOfVariables (vectorPath V ω) f (covariationDensity L ω) (realPath R ω) t := by
  have := ξ.isProbability
  refine change_of_sums (ae_all_iff.mpr fun i => (hv i).cadlag (hr i)) hf ?_ hzc
    (fun T => continuousBracket T L) (fun _ => pair_rawCovariation hv hr) (fun _ _ => rfl) ?_
  · intro T hT
    obtain ⟨_,hi,ht⟩ := pair_gradient hv hr (hf.of_le (by norm_num)) hT
    exact ht.congr_right (hi.unique (hz.value _))
  intro T hT
  filter_upwards [continuousBracket_spec (fun i => (hv i).gaussianField)
    (fun i => (hv i).finite.2) hT.le] with ω hω
  exact funext fun i => funext fun j => (hω i j).1

theorem exists_pair_ito (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f) :
    ∃ R, W.PairProcess (gradientField V f F) (gradientField V f L) R ∧
      (∀ ω, IsCadlag (fun t => R t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity L ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (covariationDensity L ω) (realPath R ω) t := by
  have hd := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have ha (i) := (hv i).adapted
  have hp := gradientField_predictable (fun i => (hv i).jumpField) ha hd
  have hg := gradientField_predictable (fun i => (hv i).gaussianField) ha hd
  obtain ⟨R,hz,_,hc⟩ := (W.pair_process_criterion hp hg).mpr (pair_gradient_finite hv hr hd)
  exact ⟨_,hz,hc,pair_ito_process hv hr hf hz (ae_of_all _ fun ω => (hc ω).isRightContinuous)⟩

/-- The two integrands can be unrelated predictable fields, and the jump
and Gaussian fields can each depend on the entire common past. -/
theorem pair_ito_of_fields (W : ξ.GaussianWhite) (hp : ∀ i, ξ.Predictable (F i))
    (hg : ∀ i, ξ.Predictable (L i)) (ha : ∀ i, ξ.LocallyAdmissible (F i))
    (he : ∀ i, LocallyFiniteEnergy (L i) P) (hf : ContDiff ℝ 2 f) :
    ∃ V R, (∀ i, W.PairProcess (F i) (L i) (V i) ∧ ∀ ω, IsCadlag (fun t => V i t ω)) ∧
      W.PairProcess (gradientField V f F) (gradientField V f L) R ∧
      (∀ ω, IsCadlag (fun t => R t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity L ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (covariationDensity L ω) (realPath R ω) t := by
  choose V hv _ hc using fun i => (W.pair_process_criterion (hp i) (hg i)).mpr ⟨ha i,he i⟩
  obtain ⟨R,hz,hd,ht⟩ := exists_pair_ito hv
    (fun i => ae_of_all _ fun ω => (hc i ω).isRightContinuous) hf
  exact ⟨_,_,fun i => ⟨hv i,hc i⟩,hz,hd,ht⟩

end GaussianWhite
end LevyIntegration.Noise
