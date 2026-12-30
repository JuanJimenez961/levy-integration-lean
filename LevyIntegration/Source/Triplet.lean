module

public import LevyIntegration.Poisson.Driver
public import LevyIntegration.Source.Extension
public import LevyIntegration.Mixed.Process

@[expose] public section

/-! # From a real Lévy triplet to a complete filtered model

The truncation is `χ z = z` for `|z| ≤ 1` and zero outside this set.
The parameter `σ` multiplies unit Gaussian white noise. Its square is
the Gaussian variance per unit of space–time volume.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}

structure Triplet where
  b : ℝ
  σ : ℝ
  ν : Measure ℝ
  noZero : ν {0} = 0
  levy : jumpMoment ν 2 1 ≠ ∞

theorem sigmaFinite_of_jumpMoment {ν : Measure ℝ} (h₀ : ν {0} = 0)
    (hν : jumpMoment ν 2 1 ≠ ∞) : SigmaFinite ν := by
  let w := fun z : ℝ => (min 1 ‖z‖ₑ) ^ (2:ℝ)
  have hw : Measurable w := by unfold w; fun_prop
  let S := fun n : ℕ => ({0} : Set ℝ) ∪ {z | ((n:ℝ≥0∞)+1)⁻¹ ≤ w z}
  refine Measure.sigmaFinite_of_countable (countable_range S) ?_ ?_
  · rintro _ ⟨n,rfl⟩
    refine measure_union_lt_top (h₀.trans_lt (by simp)) ?_
    have h1 : ((n:ℝ≥0∞)+1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
    have h2 : ((n:ℝ≥0∞)+1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
    exact (meas_ge_le_lintegral_div hw.aemeasurable h1 h2).trans_lt (ENNReal.div_lt_top hν h1)
  · rw [sUnion_range]
    apply eq_univ_of_forall
    intro z
    by_cases hz : z = 0
    · exact mem_iUnion.mpr ⟨0,Or.inl hz⟩
    have hp : 0 < w z :=
      ENNReal.rpow_pos_of_nonneg (lt_min one_pos (eNorm_pos.mpr hz)) (by norm_num)
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hp.ne'
    exact mem_iUnion.mpr ⟨n,Or.inr (le_trans (ENNReal.inv_le_inv.mpr le_self_add) hn.le)⟩

namespace Triplet

variable (T : Triplet) (d : ℕ)

instance sigmaFinite : SigmaFinite T.ν := sigmaFinite_of_jumpMoment T.noZero T.levy

abbrev pointLaw := Poisson.law (Poisson.intensity d T.ν)

def jumpOnly : Noise d (T.pointLaw d).completion :=
  (Poisson.driver d T.ν).noise T.b T.noZero T.levy

abbrev Samples := IndependentExtension.Samples d (T.pointLaw d)

abbrev probabilityMeasure : Measure (T.Samples d) :=
  IndependentExtension.probabilityMeasure d (T.pointLaw d)

instance probability : IsProbabilityMeasure (T.probabilityMeasure d) :=
  probability_completion _

def carrier : Noise d (T.probabilityMeasure d) :=
  ((Poisson.driver d T.ν).left (Gaussian.filtration d) (Gaussian.law (Gaussian.Test d))).noise
    T.b T.noZero T.levy

def isonormal : (T.carrier d).Isonormal :=
  ((GaussianDriver.canonical d).right (Poisson.filtration d T.ν) (T.pointLaw d)).isonormal
    (T.carrier d) rfl

def basis : (T.carrier d).MixedBasis := (T.isonormal d).mixedBasis T.σ

theorem parameters : (T.carrier d).ν = T.ν ∧ (T.carrier d).b = T.b ∧ (T.basis d).σ = T.σ :=
  ⟨rfl,rfl,rfl⟩

theorem process_criterion {H : Field d (T.Samples d)} (hp : (T.carrier d).Predictable H) :
    (∃ X, (T.basis d).IsProcess H X ∧ Adapted (T.carrier d).F X ∧
      ∀ ω, IsCadlag (fun t => X t ω)) ↔
    ∀ t, ∀ᵐ ω ∂T.probabilityMeasure d, (∫⁻ y, (T.carrier d).characteristic (Noise.upTo t H (y,ω)) +
      ‖T.σ * Noise.upTo t H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ :=
  (T.basis d).process_criterion hp

end Triplet

end LevyIntegration.Source
