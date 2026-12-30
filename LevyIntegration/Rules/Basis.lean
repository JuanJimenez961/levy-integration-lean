module

public import LevyIntegration.Rules.Weight
public import LevyIntegration.Rules.Congruence
public import LevyIntegration.Mixed.Convergence

@[expose] public section

/-! # Order continuity for the Lévy, Gaussian and mixed simple rules -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

theorem levy_order_continuous (ξ : Noise d P) : ξ.levyRule.OrderContinuousOnSimple := by
  intro _ hs _ _ hb ht
  exact dominated_mean_limit hs.1 hs.admissible hb ht

open GaussianWhite

theorem GaussianWhite.order_continuous (W : ξ.GaussianWhite) : W.rule.OrderContinuousOnSimple := by
  intro _ hs _ hf hb ht
  exact W.local_mean_limit hs.1 (ae_of_all _ (simple_pathEnergy_ne_top hs)) hf hb ht

theorem MixedBasis.order_continuous (B : ξ.MixedBasis) : B.rule.OrderContinuousOnSimple := by
  intro _ hs _ hf hb ht
  obtain ⟨X,hx⟩ := B.rule.exists_value _ hs
  exact B.dominated_mean hs.1 (MixedBasis.of_simple (B := B) hs hx).admissible hf hb ht

theorem MixedBasis.integrable_iff (B : ξ.MixedBasis) (hp : ξ.Predictable H) :
    B.rule.DaniellIntegrable H ↔ B.Admissible H :=
  B.white.mixed_daniell_integrable_iff B.σ hp

end LevyIntegration.Noise
