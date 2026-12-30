module

public import LevyIntegration.Regularity.Process
public import LevyIntegration.Rules.Basis

@[expose] public section

/-! # Locality and adaptedness for the concrete rules and their weights -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

theorem regular_of_adapted (hd : D.OrderContinuousOnSimple) (hl : D.Local)
    (ha : ∀ {H X}, D.IsProcess H X → Adapted ξ.F X) : D.Regular := by
  refine ⟨hd,hl,fun S hs t I hi => ?_⟩
  let _ := ξ.complete
  choose X hx using fun t => D.exists_value _ (hs.restrict_time t)
  have hv : D.IsProcess S X := ⟨hs.1,fun t => D.extension_of_simple (hs.restrict_time t) (hx t)⟩
  intro A hA
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((ha hv t) hA)
    (EventuallyEq.preimage (D.unique (hs.restrict_time t) hi (hx t)) A)

theorem Regular.weighted (h : D.Regular) (hp : ξ.Predictable H) (hi : D.DaniellIntegrable H) :
    (D.weighted h.continuous hp hi).Regular := by
  refine ⟨weighted_continuous h.continuous hp hi,?_,?_⟩
  · intro S hs I hv A ha hz
    exact Extension.local_zero hv h.continuous h.local_test (hs.1.mul hp) ha
      (fun ω hw y => by rw [Pi.mul_apply,hz ω hw y,zero_mul])
  · intro S hs t I hv
    change D.Extension (upTo t S * H) I at hv
    rw [← upTo_mul_left] at hv
    exact hv.adapted_at h.continuous h.adapted (hs.1.mul hp)

theorem weighted_process_iff (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H)
    (hi : D.DaniellIntegrable H) (hg : ξ.Predictable G) :
    (D.weighted hd hp hi).IsProcess G X ↔ D.IsProcess (G*H) X := by
  have he t := associativity hd hp hi (I := X t) (hg.upTo t)
  simp only [← upTo_mul_left] at he
  exact ⟨fun hx => ⟨hg.mul hp,fun t => (he t).mp (hx.value t)⟩,
    fun hx => ⟨hg,fun t => (he t).mpr (hx.value t)⟩⟩

end SimpleRule

theorem levyRule_process_iff (hp : ξ.Predictable H) :
    ξ.levyRule.IsProcess H X ↔ ξ.IsIntegralProcess H X := by
  have he t := (levyRule_extension (I := X t) (hp.upTo t)).trans (extension_iff_integral (hp.upTo t))
  exact ⟨fun hx t => (he t).mp (hx.value t),fun hx => ⟨hp,fun t => (he t).mpr (hx t)⟩⟩

theorem levyRule_regular (ξ : Noise d P) : ξ.levyRule.Regular := by
  apply SimpleRule.regular_of_adapted ξ.levy_order_continuous
  · intro S _ I hi A ha hz
    exact IsIntegral.locality hi ξ.isIntegral_zero ha hz
  · intro H X hx
    exact ((levyRule_process_iff hx.predictable).mp hx).adapted hx.predictable

theorem GaussianWhite.rule_process_iff (W : ξ.GaussianWhite) :
    W.rule.IsProcess H X ↔ W.IsProcess H X :=
  ⟨fun hx => ⟨hx.predictable,fun t => (W.daniell_iff_local (hx.predictable.upTo t)).mp
    (hx.value t)⟩,fun hx => ⟨hx.predictable,fun t => (hx.value t).extension⟩⟩

theorem GaussianWhite.regular (W : ξ.GaussianWhite) : W.rule.Regular := by
  apply SimpleRule.regular_of_adapted W.order_continuous
  · intro S _ I hi A ha hz
    exact W.laws.locality (Integral.localIntegral hi) W.laws.zero ha hz
  · intro H X hx
    exact (W.rule_process_iff.mp hx).adapted

theorem MixedBasis.rule_process_iff (B : ξ.MixedBasis) :
    B.rule.IsProcess H X ↔ B.IsProcess H X :=
  ⟨fun hx => ⟨hx.predictable,fun t => ⟨hx.predictable.upTo t,hx.value t⟩⟩,
    fun hx => ⟨hx.predictable,fun t => (hx.value t).extension⟩⟩

theorem MixedBasis.regular (B : ξ.MixedBasis) : B.rule.Regular := by
  apply SimpleRule.regular_of_adapted B.order_continuous
  · intro S hs I hi A ha hz
    exact B.laws.locality (of_simple (B := B) hs hi) B.laws.zero ha hz
  · intro H X hx
    exact (B.rule_process_iff.mp hx).adapted

end LevyIntegration.Noise
