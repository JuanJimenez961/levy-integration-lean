module

public import LevyIntegration.Inhomogeneous.Series
public import LevyIntegration.Inhomogeneous.Values
public import LevyIntegration.Source.Values

@[expose] public section

/-! # Countable additivity almost surely for each disjoint sequence -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable (L : LevyKernel d ξ.ν) (W : ξ.GaussianWhite)

theorem countably_additive_ae {A : ℕ → L.Window} {D : L.Window}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) (he : D.val = ⋃ i, (A i).val) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, L.value W (A i) ω)
      atTop (𝓝 (L.value W D ω)) := by
  let := ξ.isProbability
  exact IndependentSeries.tendsto_ae (fun i => (L.integral W (A i)).measurable)
    (L.value_independent W hd) (L.countably_additive W hd he)

end LevyKernel

namespace Source.Triplet

theorem countably_additive_ae (T : Triplet) {A : ℕ → Window d} {D : Window d}
    (hd : Pairwise fun i j => Disjoint (A i).val (A j).val) (he : D.val = ⋃ i, (A i).val) :
    ∀ᵐ ω ∂T.probabilityMeasure d, Tendsto (fun n => ∑ i ∈ Finset.range n, T.value (A i) ω)
      atTop (𝓝 (T.value D ω)) :=
  IndependentSeries.tendsto_ae (fun i => (T.integral (A i)).aemeasurable)
    (T.independently_scattered hd) (T.countably_additive hd he)

end Source.Triplet

end LevyIntegration
