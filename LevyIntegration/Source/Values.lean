module

public import LevyIntegration.Source.Triplet
public import LevyIntegration.Mixed.Scattering

@[expose] public section

/-! # Independently scattered values indexed by sets of finite volume -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {D : Set (ST d)} {X : Ω → ℝ}

theorem Noise.MixedBasis.Value.integral (hx : B.Value D X) :
    B.IsIntegral (deterministic (D.indicator 1)) X := by
  obtain ⟨hm,_,J,G,hj,hg,he⟩ := hx
  exact (of_components (ξ.deterministic_predictable (measurable_one.indicator hm))
    hj (hg.smul B.σ).localIntegral).congr he.symm

namespace Source.Triplet

abbrev Window (d : ℕ) := {D : Set (ST d) // MeasurableSet D ∧ base d D ≠ ∞}

variable (T : Triplet)

def exponent (u : ℝ) : ℂ :=
  ↑(T.b * u) * Complex.I + (∫ z, jumpTerm u z ∂T.ν) - (↑T.σ * (u:ℂ)) ^ 2 / 2

/-- One representative per set. Equality and countable additivity of
the random measure are understood in probability. -/
def value (D : Window d) : T.Samples d → ℝ :=
  ((T.basis d).exists_value D.property.1 D.property.2).choose

theorem isValue (D : Window d) : (T.basis d).Value D.val (T.value D) :=
  ((T.basis d).exists_value D.property.1 D.property.2).choose_spec

theorem integral (D : Window d) :
    (T.basis d).IsIntegral (deterministic (D.val.indicator 1)) (T.value D) :=
  (T.isValue D).integral

theorem levy_khintchine (D : Window d) (u : ℝ) :
    charFun ((T.probabilityMeasure d).map (T.value D)) u =
      Complex.exp ((base d).real D.val • T.exponent u) :=
  (T.isValue D).charFun u

theorem independently_scattered {ι : Type*} {A : ι → Window d}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) :
    iIndepFun (fun i => T.value (A i)) (T.probabilityMeasure d) := by
  refine Noise.MixedBasis.IsIntegral.iIndepFun (fun i => T.integral (A i))
    (fun i => measurable_one.indicator (A i).property.1) ?_
  intro i j h y
  by_cases hy : y ∈ (A i).val
  · exact Or.inr (indicator_of_notMem (disjoint_left.mp (hd h) hy) _)
  · exact Or.inl (indicator_of_notMem hy _)

theorem countably_additive {A : ℕ → Window d} {D : Window d}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) (he : D.val = ⋃ i, (A i).val) :
    TendstoInMeasure (T.probabilityMeasure d)
      (fun n => ∑ i ∈ Finset.range n, T.value (A i)) atTop (T.value D) := by
  have hx := T.isValue D
  rw [he] at hx
  exact hx.countably_additive (fun i => T.isValue (A i)) hd

end Source.Triplet

end LevyIntegration
