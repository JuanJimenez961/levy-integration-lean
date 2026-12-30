module

public import LevyIntegration.SpatialDaniell.Simple
public import LevyIntegration.Kernel.Ito

@[expose] public section

/-! # Spatial formulas for drift and continuous quadratic covariation -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

open GaussianWhite Ito
variable {κ : Kernel ℝ E}

def driftProcess (μ : Measure (ℝ × E)) (C : LocalTriplet α)
    (p : (ℝ × E) × Ω → α) (H : Integrand E Ω) (t : ℝ≥0) (ω : Ω) :=
  ∫ y, C.corrected (p (y,ω)) (beforeTime t H (y,ω)) ∂μ

def covariance (μ : Measure (ℝ × E)) (C : LocalTriplet α)
    (p : (ℝ × E) × Ω → α) (H G : Integrand E Ω) (t : ℝ≥0) (ω : Ω) :=
  ∫ y, (C.σ (p (y,ω))*beforeTime t H (y,ω)) * (C.σ (p (y,ω))*beforeTime t G (y,ω)) ∂μ

theorem Represents.driftProcess (h : T.Represents B C p) (hh : Measurable H) :
    B.driftProcess (T.pull H) = Transport.driftProcess μ C p H := by
  funext t ω
  rw [KernelModel.driftProcess,← pull_beforeTime,KernelModel.driftValue,Transport.driftProcess]
  apply T.integral
  · have hm := (predictableSpace_iff.mp h.predictable).1
    exact C.corrected_measurable.comp
      ((hm.prodMk (beforeTime_measurable hh t)).comp (measurable_prodMk_right (y := ω)))
  · intro y hy
    rw [KernelModel.drift,h.drift y hy,T.pull_inside _ hy]
  intro y hy
  rw [KernelModel.drift,T.pull_outside _ hy,KernelModel.driftAt_zero]

theorem Represents.bracket (h : T.Represents B C p) (hh : Measurable H) (hg : Measurable G) :
    GaussianWhite.bracket (B.σ*T.pull H) (B.σ*T.pull G) = covariance μ C p H G := by
  funext t ω
  rw [GaussianWhite.bracket,covariance,upTo_mul_right,upTo_mul_right,
    ← pull_beforeTime,← pull_beforeTime]
  apply T.integral
  · have hm := C.diffusion_meas.comp (predictableSpace_iff.mp h.predictable).1
    exact ((hm.mul (beforeTime_measurable hh t)).mul
      (hm.mul (beforeTime_measurable hg t))).comp (measurable_prodMk_right (y := ω))
  · intro y hy
    simp only [Pi.mul_apply,h.diffusion y hy,T.pull_inside _ hy]
  intro y hy
  simp [T.pull_outside _ hy]

theorem Fiberwise.integral (h : T.Fiberwise κ) (s : ℝ) {f : E → ℝ} {g : Space d → ℝ}
    (hf : Measurable f) (he : ∀ x, (s,x) ∈ T.domain → g x = f (T.loc (s,x)))
    (hz : ∀ x, (s,x) ∉ T.domain → g x = 0) :
    (∫ x, g x) = ∫ x, f x ∂κ s := by
  have hd := T.measurable.preimage (measurable_prodMk_left (x := s))
  have hg : g = (Prod.mk s ⁻¹' T.domain).indicator (fun x => f (T.loc (s,x))) := by
    funext x
    by_cases hx : (s,x) ∈ T.domain
    · rw [indicator_of_mem (show x ∈ Prod.mk s ⁻¹' T.domain from hx)]
      exact he x hx
    rw [indicator_of_notMem (show x ∉ Prod.mk s ⁻¹' T.domain from hx)]
    exact hz x hx
  rw [hg,integral_indicator hd,← (h s).map_eq,integral_map (h s).measurable.aemeasurable
    hf.aestronglyMeasurable]

variable {ι : Type*} {F : ι → Integrand E Ω}

/-- Continuous matrix bracket density with respect to time. -/
def covariationDensity (κ : Kernel ℝ E) (C : LocalTriplet α) (p : (ℝ × E) × Ω → α)
    (F : ι → Integrand E Ω) (ω : Ω) (i j : ι) (s : ℝ) :=
  ∫ x, (C.σ (p ((s,x),ω))*F i ((s,x),ω)) * (C.σ (p ((s,x),ω))*F j ((s,x),ω)) ∂κ s

theorem Represents.density (h : T.Represents B C p) (hf : T.Fiberwise κ)
    (hm : ∀ i, Measurable (F i)) :
    B.covariationDensity (fun i => T.pull (F i)) = covariationDensity κ C p F := by
  funext ω i j s
  apply hf.integral s
  · have hs := C.diffusion_meas.comp (predictableSpace_iff.mp h.predictable).1
    exact ((hs.mul (hm i)).mul (hs.mul (hm j))).comp
      ((measurable_prodMk_left (x := s)).prodMk (measurable_const (a := ω)))
  · intro x hx
    simp only [Pi.mul_apply,h.diffusion _ hx,T.pull_inside _ hx,point]
  intro x hx
  simp [T.pull_outside _ hx]

end Transport
end Spatial
end LevyIntegration
