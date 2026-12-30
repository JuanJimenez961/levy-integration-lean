module

public import LevyIntegration.Rules.Basis

@[expose] public section

/-! # Triangle inequality and closure for the mixed Daniell mean -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

namespace MixedBasis

theorem Admissible.smul (ha : B.Admissible H) (hp : ξ.Predictable H) (c : ℝ) :
    B.Admissible (c • H) := by
  obtain ⟨_,hi⟩ := B.exists_integral hp ha
  exact (hi.smul c).admissible

theorem Admissible.mul_bounded (ha : B.Admissible H) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) {c : ℝ} (hb : ∀ z, |G z| ≤ c) : B.Admissible (G*H) := by
  refine (ha.smul hp c).mono (hp.smul c) (hg.mul hp) fun z => ?_
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hb z).trans (le_abs_self _)) (abs_nonneg _)

theorem Admissible.mul_simple (ha : B.Admissible H) (hp : ξ.Predictable H)
    (hg : ξ.SimpleField G) : B.Admissible (G*H) := by
  obtain ⟨c,hc⟩ := (hg.2.1.image (fun x => |x|)).bddAbove
  exact ha.mul_bounded hp hg.1 (c := c) fun z => hc ⟨G z,mem_range_self _,rfl⟩

/-- Triangle inequality inherited from order continuity on simple fields. -/
theorem mean_add_le (B : ξ.MixedBasis) (hp : ξ.Predictable H) (_hg : ξ.Predictable G) :
    B.rule.mean (H+G) ≤ B.rule.mean H + B.rule.mean G :=
  B.order_continuous.mean_add_le hp G

/-- Closedness of the domain under convergence to a predictable field. -/
theorem admissible_of_mean_limit {F : ℕ → Field d Ω}
    (hp : ξ.Predictable H) (hf : ∀ n, ξ.Predictable (F n)) (ha : ∀ n, B.Admissible (F n))
    (hm : Tendsto (fun n => B.rule.mean (H-F n)) atTop (𝓝 0)) :
    B.Admissible H :=
  (B.integrable_iff hp).mp (B.order_continuous.closed hp hf
    (fun n => (B.integrable_iff (hf n)).mpr (ha n)) hm)

end MixedBasis
end LevyIntegration.Noise
