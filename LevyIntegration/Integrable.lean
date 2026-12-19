module

public import LevyIntegration.CountFinite
public import LevyIntegration.LevelPredictable

@[expose] public section

/-!
# The cutoff integrals are finite under the characteristic criterion

There is no need to require integrability of the three ordinary terms
in the definition of the stochastic integral.
-/
open MeasureTheory Set
open scoped NNReal ENNReal
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω}

theorem Noise.Predictable.sub (hH : ξ.Predictable H) (hG : ξ.Predictable G) :
    ξ.Predictable (H-G) :=
  ⟨hH.measurable.sub hG.measurable, hH.predictable.sub hG.predictable⟩

theorem Noise.Predictable.comp {f : ℝ → ℝ} (hH : ξ.Predictable H) (hf : Measurable f) :
    ξ.Predictable (f ∘ H) :=
  ⟨hf.comp hH.measurable, hf.comp hH.predictable⟩

theorem Noise.Predictable.finite (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ξ.finiteApproximants H :=
  ξ.finiteApproximants_of_counts hH.measurable ha (Noise.counts_of_sampled hH.measurable
    (Noise.sampled_finite_of_stop hH ha (hH.beforeLevel hH ha)))

end LevyIntegration
