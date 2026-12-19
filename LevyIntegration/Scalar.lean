module

public import LevyIntegration.Integrable

@[expose] public section

/-!
# Scalar inequalities for localized stochastic integrals

The integrands may depend on the entire past. The event E is only used
to identify retained jumps, and need not be measurable at earlier times.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

abbrev Mark (d : ℕ) := ST d × ℝ
abbrev MarkField (d : ℕ) (Ω : Type*) := Ω → Mark d → ℝ

structure Noise.RealPredictable (ξ : Noise d P) (R : MarkField d Ω) : Prop where
  measurable : Measurable (Function.uncurry R)
  predictable : Measurable[(ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)]
    (fun q : ((ℝ≥0 × Ω) × Space d) × ℝ =>
      R q.1.1.2 (((q.1.1.1 : ℝ), q.1.2), q.2))

def Noise.Linear (ξ : Noise d P) : Prop :=
  ∀ {H G : Field d Ω} {I J : Ω → ℝ}, ξ.Predictable H → ξ.Predictable G →
    ξ.IsIntegral H I → ξ.IsIntegral G J → ξ.IsIntegral (H-G) (I-J)

/-- The deterministic correction for the localized representation. -/
def Noise.correction (_ξ : Noise d P) (p : ℝ) (H : Field d Ω) (R : MarkField d Ω)
    (ω : Ω) (a : Mark d) : ℝ :=
  (if 1 ≤ p then R ω a else 0) - χ (H (a.1,ω) * a.2)

def Noise.localDrift (ξ : Noise d P) (p : ℝ) (H : Field d Ω) (R : MarkField d Ω)
    (ω : Ω) : ℝ :=
  ∫ y, ξ.drift (H (y,ω)) + ∫ z, ξ.correction p H R ω (y,z) ∂ξ.ν ∂base d

/-- The predictable integrand R agrees with H z at every observed point on E.
Only finite intensity changes to H z are allowed on this event. -/
def Noise.Agrees (ξ : Noise d P) (H : Field d Ω) (R : MarkField d Ω) (E : Set Ω) : Prop :=
  ∀ᵐ ω ∂P, ω ∈ E →
    (∀ᵐ a ∂ξ.N ω, R ω a = H (a.1,ω) * a.2) ∧
    ξ.intensity {a | R ω a ≠ H (a.1,ω) * a.2} ≠ ∞

def Noise.LocalMoment (ξ : Noise d P) (p : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ {H : Field d Ω} {I : Ω → ℝ} {R : MarkField d Ω} {E : Set Ω},
    ξ.Predictable H → ξ.IsIntegral H I → ξ.RealPredictable R →
    MeasurableSet E → ξ.Agrees H R E →
    (∫⁻ ω in E, ‖I ω - ξ.localDrift p H R ω‖ₑ ^ p ∂P) ≤
      C * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P

end LevyIntegration
