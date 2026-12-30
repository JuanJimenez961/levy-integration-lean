module

public import LevyIntegration.Marked.Localization
public import LevyIntegration.Rules.Split
public import LevyIntegration.Gaussian.LocalAlgebra

@[expose] public section

/-! # Predictable coefficients and mark transformations on a common noise space -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

/-- Scale a mark field by an integrand that cannot see the current mark. -/
def scaleMark (H : Field d Ω) (R : MarkField d Ω) : MarkField d Ω :=
  fun ω a => H (a.1,ω) * R ω a

theorem RealPredictable.scaleMark (hr : ξ.RealPredictable R) (hp : ξ.Predictable H) :
    ξ.RealPredictable (Noise.scaleMark H R) :=
  ⟨(hp.measurable.comp (measurable_snd.fst.prodMk measurable_fst)).mul hr.measurable,
    (hp.predictable.comp measurable_fst).mul hr.predictable⟩

theorem RealPredictable.integral_marks (hr : ξ.RealPredictable R) :
    ξ.Predictable (fun p => ∫ z, R p.2 (p.1,z) ∂ξ.ν) := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (fun p : (ST d × Ω) × ℝ => R p.1.2 (p.1.1,p.2)) :=
    hr.measurable.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  have hp := hr.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ)] at hp
  let : MeasurableSpace ((ℝ≥0 × Ω) × Space d) := ξ.F.predictable.prod (borel (Space d))
  exact hp.stronglyMeasurable.integral_prod_right'.measurable

/-- A driving white noise and Poisson measure with predictable coefficients.
The transformed measure can discard marks by sending them to zero.
Random coefficients generally destroy independent scattering. -/
structure KernelModel (ξ : Noise d P) where
  W : ξ.GaussianWhite
  b : Field d Ω
  σ : Field d Ω
  K : MarkField d Ω
  drift_pred : ξ.Predictable b
  diffusion_pred : ξ.Predictable σ
  mark_pred : ξ.RealPredictable K
  levy : ∀ q, ξ.markDensity cutSquare K q ≠ ∞

namespace KernelModel

variable {B : ξ.KernelModel}

def driftAt (B : ξ.KernelModel) (q : ST d × Ω) (h : ℝ) :=
  B.b q * h + ∫ z, χ (h * B.K q.2 (q.1,z)) - h * χ (B.K q.2 (q.1,z)) ∂ξ.ν

def jumpRate (B : ξ.KernelModel) (q : ST d × Ω) (h : ℝ) :=
  ∫⁻ z, cutSquare (h * B.K q.2 (q.1,z)) ∂ξ.ν

def rate (B : ξ.KernelModel) (q : ST d × Ω) (h : ℝ) :=
  ‖B.driftAt q h‖ₑ + B.jumpRate q h + markSquare (B.σ q * h)

def drift (B : ξ.KernelModel) (H : Field d Ω) : Field d Ω := fun q => B.driftAt q (H q)

def mass (B : ξ.KernelModel) (H : Field d Ω) (ω : Ω) :=
  ∫⁻ y, B.rate (y,ω) (H (y,ω)) ∂base d

def cap (B : ξ.KernelModel) (H : Field d Ω) := ∫⁻ ω, min 1 (B.mass H ω) ∂P

def Admissible (B : ξ.KernelModel) (H : Field d Ω) : Prop :=
  ∀ᵐ ω ∂P, B.mass H ω ≠ ∞

def LocallyAdmissible (B : ξ.KernelModel) (H : Field d Ω) : Prop :=
  ∀ t, B.Admissible (upTo t H)

/-- A local assumption on the model, used only to define the simple rule
on the library's full collection of deterministic finite-volume windows. -/
def FiniteWindows (B : ξ.KernelModel) : Prop :=
  ∀ D : Set (ST d), MeasurableSet D → base d D ≠ ∞ →
    ∀ᵐ ω ∂P, (∫⁻ y in D, B.rate (y,ω) 1 ∂base d) ≠ ∞

theorem drift_predictable (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    ξ.Predictable (B.drift H) :=
  (B.drift_pred.mul hp).add (((B.mark_pred.scaleMark hp).clipped.difference
    (B.mark_pred.clipped.scaleMark hp)).integral_marks)

theorem rate_meas (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    Measurable (fun q => B.rate q (H q)) :=
  ((B.drift_predictable hp).measurable.eNorm.add
    ((B.mark_pred.scaleMark hp).markDensity cutSquare_meas)).add
    (markSquare_meas.comp (B.diffusion_pred.mul hp).measurable)

theorem mass_meas (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    Measurable (B.mass H) := (B.rate_meas hp).lintegral_prod_left'

theorem mass_split (B : ξ.KernelModel) (hp : ξ.Predictable H) (ω : Ω) :
    B.mass H ω = (∫⁻ y, ‖B.drift H (y,ω)‖ₑ ∂base d) +
      ξ.markMass cutSquare (scaleMark H B.K) ω + pathEnergy (B.σ * H) ω := by
  have hm : Measurable (fun y => B.drift H (y,ω)) := (B.drift_predictable hp).measurable.comp
    (measurable_prodMk_right (y := ω))
  have hu : Measurable (fun y => ξ.markDensity cutSquare (scaleMark H B.K) (y,ω)) :=
    ((B.mark_pred.scaleMark hp).markDensity cutSquare_meas).comp
    (measurable_prodMk_right (y := ω))
  rw [pathEnergy,(B.mark_pred.scaleMark hp).mass_eq cutSquare_meas,← lintegral_add_left hm.eNorm,
    ← lintegral_add_left (show Measurable (fun y => ‖B.drift H (y,ω)‖ₑ +
      ξ.markDensity cutSquare (scaleMark H B.K) (y,ω)) from hm.eNorm.add hu)]
  rfl

theorem mass_finite_iff (B : ξ.KernelModel) (hp : ξ.Predictable H) (ω : Ω) :
    B.mass H ω ≠ ∞ ↔ Integrable (fun y => B.drift H (y,ω)) (base d) ∧
      ξ.markMass cutSquare (scaleMark H B.K) ω ≠ ∞ ∧ pathEnergy (B.σ * H) ω ≠ ∞ := by
  have hm : Measurable (fun y => B.drift H (y,ω)) :=
    (B.drift_predictable hp).measurable.comp measurable_prodMk_right
  rw [B.mass_split hp,ENNReal.add_ne_top,ENNReal.add_ne_top,and_assoc,
    Integrable,and_iff_right hm.aestronglyMeasurable,hasFiniteIntegral_def,lt_top_iff_ne_top]

theorem admissible_iff (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.Admissible H ↔
      (∀ᵐ ω ∂P, Integrable (fun y => B.drift H (y,ω)) (base d)) ∧
      (∀ᵐ ω ∂P, ξ.markMass cutSquare (scaleMark H B.K) ω ≠ ∞) ∧
      (∀ᵐ ω ∂P, pathEnergy (B.σ * H) ω ≠ ∞) := by
  rw [← eventually_and,← eventually_and]
  exact eventually_congr (ae_of_all _ fun ω => B.mass_finite_iff hp ω)

end KernelModel
end LevyIntegration.Noise
