module

public import LevyIntegration.Noise
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# The characteristic cutoff for a Lévy basis
The cutoff is applied to H z. Convergence is in probability.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def χ (z : ℝ) : ℝ := if |z| ≤ 1 then z else 0

def Noise.drift (ξ : Noise d P) (h : ℝ) : ℝ :=
  ξ.b * h + ∫ z, χ (h*z) - h * χ z ∂ξ.ν

def Noise.characteristic (ξ : Noise d P) (h : ℝ) : ℝ≥0∞ :=
  ‖ξ.drift h‖ₑ + scaledMoment ξ.ν 2 h

def Noise.admissible (ξ : Noise d P) (H : Field d Ω) : Prop :=
  ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d) ≠ ∞

def above (n : ℕ) (r : ℝ) : ℝ := if 1 / ((n : ℝ) + 1) < |r| then r else 0

/-- Compensate only the retained transformed jumps of absolute size at most one. -/
def Noise.approx (ξ : Noise d P) (H : Field d Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (∫ y, ξ.drift (H (y,ω)) ∂base d) +
  (∫ a, above n (H (a.1,ω) * a.2) ∂ξ.N ω) -
  ∫ a, χ (above n (H (a.1,ω) * a.2)) ∂ξ.intensity

/-- Finiteness of the ordinary integrals in the truncated representation. -/
def Noise.finiteApproximants (ξ : Noise d P) (H : Field d Ω) : Prop :=
  ∀ᵐ ω ∂P, Integrable (fun y => ξ.drift (H (y,ω))) (base d) ∧
    ∀ n : ℕ, Integrable (fun a => above n (H (a.1,ω) * a.2)) (ξ.N ω) ∧
      Integrable (fun a => χ (above n (H (a.1,ω) * a.2))) ξ.intensity

def Noise.IsIntegral (ξ : Noise d P) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ξ.admissible H ∧ TendstoInMeasure P (ξ.approx H) atTop I

/-- Equality of integrands for the intensity and for the random measure
implies equality of their stochastic integrals, by uniqueness of the limit. -/
theorem Noise.IsIntegral.congr {ξ : Noise d P} {H G : Field d Ω} {I J : Ω → ℝ}
    (hi : ξ.IsIntegral H I) (hj : ξ.IsIntegral G J)
    (he : H =ᵐ[(base d).prod P] G)
    (hn : ∀ᵐ ω ∂P, ∀ᵐ a ∂ξ.N ω, H (a.1,ω) = G (a.1,ω)) :
    I =ᵐ[P] J := by
  let _ := ξ.isProbability
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have he' : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, H (y,ω) = G (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  have happ : ∀ n, ξ.approx H n =ᵐ[P] ξ.approx G n := by
    intro n
    filter_upwards [he', hn] with ω hw hw'
    have hm : ∀ᵐ a ∂ξ.intensity, H (a.1,ω) = G (a.1,ω) :=
      Measure.quasiMeasurePreserving_fst.ae hw
    unfold Noise.approx
    congr 1
    · congr 1
      · apply integral_congr_ae
        filter_upwards [hw] with y hy
        simp only [hy]
      · apply integral_congr_ae
        filter_upwards [hw'] with y hy
        simp only [hy]
    · apply integral_congr_ae
      filter_upwards [hm] with y hy
      simp only [hy]
  exact tendstoInMeasure_ae_unique (hi.2.congr happ (Filter.EventuallyEq.refl _ _)) hj.2

end LevyIntegration
