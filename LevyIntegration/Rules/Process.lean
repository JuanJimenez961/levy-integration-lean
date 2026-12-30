module

public import LevyIntegration.Rules.Laws
public import LevyIntegration.Rules.Weight
public import LevyIntegration.Calculus.FirstOrder

@[expose] public section

/-! # Time-indexed Daniell integrals and local associativity -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ}

/-- A single version representing every deterministic time restriction. -/
structure IsProcess (D : ξ.SimpleRule) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  value : ∀ t, D.Extension (upTo t H) (X t)

theorem IsProcess.integral (hx : D.IsProcess H X) (t : ℝ≥0) :
    D.Integral (upTo t H) (X t) := ⟨hx.predictable.upTo t,hx.value t⟩

theorem IsProcess.initial (hx : D.IsProcess H X) : X 0 =ᵐ[P] 0 := by
  have h := hx.value 0
  rw [upTo_initial] at h
  exact h.unique D.extension_zero ξ.simpleField_zero.1

theorem IsProcess.unique (hx : D.IsProcess H X) (hy : D.IsProcess H Y) (t : ℝ≥0) :
    X t =ᵐ[P] Y t := (hx.value t).unique (hy.value t) (hx.predictable.upTo t)

theorem IsProcess.indistinguishable (hx : D.IsProcess H X) (hy : D.IsProcess H Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := rightContinuous_ae_eq (hx.unique hy) hr hs

theorem IsProcess.associativity (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hg : ξ.Predictable G) :
    (∀ t, (D.weighted hd (hx.predictable.upTo t) (hx.value t).integrable).Extension G (Y t)) ↔
      D.IsProcess (G*H) Y := by
  have he (t : ℝ≥0) : G * upTo t H = upTo t (G*H) := by
    rw [mul_comm,← upTo_mul_left,mul_comm]
  simp only [SimpleRule.associativity hd _ _ hg,he]
  exact ⟨fun h => ⟨hg.mul hx.predictable,h⟩,fun h => h.value⟩

end SimpleRule
end LevyIntegration.Noise
