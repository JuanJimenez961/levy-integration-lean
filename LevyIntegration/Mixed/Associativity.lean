module

public import LevyIntegration.Mixed.Mean
public import LevyIntegration.Mixed.Process

@[expose] public section

/-! # Associativity of mixed Lévy integration

The integral of a simple test against the random measure weighted by
`H` is the original integral of the product. The weighted Daniell mean
is then defined by its own supremum over simple tests. The equality of
means and the identification of the extensions hold without a lower
bound on the weight.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

variable {K : Field d Ω}

/-- Integrate simple fields against the random measure with density `H`. -/
def weightedRule (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H) :
    ξ.SimpleRule where
  value S X := B.IsIntegral (S*H) X
  exists_value _ hs := B.exists_integral (hs.1.mul hp) (ha.mul_simple hp hs)
  measurable _ hi := hi.aemeasurable
  unique _ hi hj := hi.unique hj
  sub _ _ hi hj := by rw [sub_mul]; exact hi.sub hj

theorem weighted_sameTests (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H) :
    (B.weightedRule hp ha).SameTests
      (B.rule.weighted B.order_continuous hp ((B.integrable_iff hp).mpr ha)) := by
  intro S hs I
  exact ⟨fun h => IsIntegral.extension h,fun h => ⟨hs.1.mul hp,h⟩⟩

/-- No measurability assumption on the argument of the inner mean is needed. -/
theorem weighted_mean (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (K : Field d Ω) : (B.weightedRule hp ha).mean K = B.rule.mean (K*H) := by
  rw [(B.weighted_sameTests hp ha).mean,SimpleRule.weighted_mean]

theorem weighted_outerMean (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hk : ξ.Predictable K) :
    (B.weightedRule hp ha).outerMean K = B.rule.outerMean (K*H) := by
  rw [SimpleRule.outerMean_eq _ hk,SimpleRule.outerMean_eq _ (hk.mul hp),weighted_mean]

theorem weighted_integrable_iff (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hk : ξ.Predictable K) :
    (B.weightedRule hp ha).DaniellIntegrable K ↔ B.Admissible (K*H) := by
  rw [(B.weighted_sameTests hp ha).integrable,SimpleRule.weighted_integrable_iff _ _ _ hk,
    B.integrable_iff (hk.mul hp)]

/-- Equality of values on the exact domain, including unbounded predictable
multipliers and the degenerate case of an identically zero weight. -/
theorem associativity (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hk : ξ.Predictable K) :
    (B.weightedRule hp ha).Extension K I ↔ B.IsIntegral (K*H) I := by
  rw [(B.weighted_sameTests hp ha).extension,SimpleRule.associativity _ _ _ hk]
  exact ⟨fun h => ⟨hk.mul hp,h⟩,IsIntegral.extension⟩

/-- On the half-line only local admissibility of the weight is required. -/
theorem process_associativity (B : ξ.MixedBasis) (hp : ξ.Predictable H)
    (ha : B.LocallyAdmissible H) (hk : ξ.Predictable K) {X : ℝ≥0 → Ω → ℝ} :
    (∀ t, (B.weightedRule (hp.upTo t) (ha t)).Extension K (X t)) ↔
      B.IsProcess (K*H) X := by
  have he (t) : K * upTo t H = upTo t (K*H) := by
    funext z
    simp only [upTo,Pi.mul_apply,indicator]
    split <;> simp
  simp_rw [fun t => B.associativity (hp.upTo t) (ha t) hk,he]
  exact ⟨fun h => ⟨hk.mul hp,h⟩,fun h => h.value⟩

end LevyIntegration.Noise.MixedBasis
