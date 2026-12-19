module

public import LevyIntegration.Variance.Colored.Convolution
public import LevyIntegration.Variance.Martingale
public import LevyIntegration.Variance.Covariance
public import LevyIntegration.Algebra.Integral
public import LevyIntegration.Process.Integral

@[expose] public section

/-!
# Finite-variance colored stochastic integration

We impose square integrability after convolution. Both constructions
use the same Poisson random measure.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {κ : Space d → ℝ}
    {I J : Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}

/-- The physical-space domain of the colored integral. -/
structure ColorDomain (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) : Prop where
  kernel : Measurable κ
  predictable : ξ.Predictable H
  convolution : Convolvable κ H P
  energy : fieldEnergy (color κ H) P ≠ ∞

theorem ColorDomain.transformed (h : ξ.ColorDomain κ H) : ξ.Predictable (color κ H) :=
  h.predictable.color h.kernel

/-- X(H) = L(H ∗ κ), with all conditions for the real stochastic integral included. -/
structure ColoredIntegral (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω)
    (I : Ω → ℝ) : Prop where
  white : ξ.White
  domain : ξ.ColorDomain κ H
  value : ξ.IsIntegral (color κ H) I

theorem White.exists_colored (hw : ξ.White) (h : ξ.ColorDomain κ H) :
    ∃ I, Measurable I ∧ ξ.ColoredIntegral κ H I := by
  obtain ⟨I,hm,hi,_⟩ := hw.exists_integral h.transformed h.energy
  exact ⟨I,hm,hw,h,hi⟩

theorem White.colored_iff_compensated (hw : ξ.White) (h : ξ.ColorDomain κ H) :
    ξ.ColoredIntegral κ H I ↔ ξ.CompensatedL2 (jump (color κ H)) I :=
  ⟨fun hi => (hw.integral_iff h.transformed h.energy).mp hi.value,
    fun hi => ⟨hw,h,(hw.integral_iff h.transformed h.energy).mpr hi⟩⟩

theorem White.colored_iff_daniell (hw : ξ.White) (h : ξ.ColorDomain κ H) :
    ξ.ColoredIntegral κ H I ↔ ξ.Extension (color κ H) I :=
  ⟨fun hi => (extension_iff_integral h.transformed).mpr hi.value,
    fun hi => ⟨hw,h,(extension_iff_integral h.transformed).mp hi⟩⟩

theorem ColoredIntegral.unique (hi : ξ.ColoredIntegral κ H I) (hj : ξ.ColoredIntegral κ H J) :
    I =ᵐ[P] J :=
  hi.value.congr_ae hj.value hi.domain.transformed hj.domain.transformed (EventuallyEq.refl _ _)

theorem ColoredIntegral.mean_zero (hi : ξ.ColoredIntegral κ H I) :
    (∫ ω, I ω ∂P) = 0 :=
  hi.white.mean_zero hi.domain.transformed hi.domain.energy hi.value

theorem ColoredIntegral.memLp (hi : ξ.ColoredIntegral κ H I) : MemLp I 2 P :=
  hi.white.memLp hi.domain.transformed hi.domain.energy hi.value

theorem ColoredIntegral.isometry (hi : ξ.ColoredIntegral κ H I) :
    (∫ ω, I ω ^ 2 ∂P) = ξ.variance.toReal *
      ∫ z, color κ H z ^ 2 ∂(base d).prod P :=
  hi.white.second_moment hi.domain.transformed hi.domain.energy hi.value

theorem ColoredIntegral.covariance (hi : ξ.ColoredIntegral κ H I) (hj : ξ.ColoredIntegral κ G J) :
    (∫ ω, I ω * J ω ∂P) = ξ.variance.toReal *
      ∫ z, color κ H z * color κ G z ∂(base d).prod P :=
  hi.white.covariance hi.domain.transformed hj.domain.transformed hi.domain.energy
    hj.domain.energy hi.value hj.value

theorem ColorDomain.sub (h : ξ.ColorDomain κ H) (g : ξ.ColorDomain κ G) :
    ξ.ColorDomain κ (H-G) := by
  let _ := ξ.isProbability
  refine ⟨h.kernel,h.predictable.sub g.predictable,h.convolution.sub g.convolution,?_⟩
  apply (fieldEnergy_ne_top_iff ((h.predictable.sub g.predictable).color h.kernel).measurable).mpr
  have h1 := (fieldEnergy_ne_top_iff h.transformed.measurable).mp h.energy
  have h2 := (fieldEnergy_ne_top_iff g.transformed.measurable).mp g.energy
  exact (h1.sub h2).ae_eq (h.convolution.color_sub g.convolution).symm

theorem ColoredIntegral.sub (hi : ξ.ColoredIntegral κ H I) (hj : ξ.ColoredIntegral κ G J) :
    ξ.ColoredIntegral κ (H-G) (I-J) := by
  have h := hi.domain.sub hj.domain
  obtain ⟨K,_,hk⟩ := hi.white.exists_colored h
  have hp := hi.domain.transformed
  have hq := hj.domain.transformed
  have e := hk.value.congr_ae (ξ.linear hp hq hi.value hj.value) h.transformed
    (hp.sub hq) (hi.domain.convolution.color_sub hj.domain.convolution)
  exact ⟨hi.white,h,hk.value.1,hk.value.2.congr (fun _ => EventuallyEq.rfl) e⟩

theorem ColoredIntegral.difference_isometry (hi : ξ.ColoredIntegral κ H I)
    (hj : ξ.ColoredIntegral κ G J) :
    (∫⁻ ω, ‖I ω - J ω‖ₑ ^ (2:ℝ) ∂P) = ξ.variance * fieldEnergy (color κ (H-G)) P :=
  hi.white.energy_eq (hi.sub hj).domain.transformed (hi.sub hj).domain.energy (hi.sub hj).value

end LevyIntegration.Noise
