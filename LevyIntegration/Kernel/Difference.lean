module

public import LevyIntegration.Kernel.Convergence
public import LevyIntegration.Marked.Correction

@[expose] public section

/-! # Subtraction and the compensating drift -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}

theorem driftAt_sub (B : ξ.KernelModel) (q : ST d × Ω) (x y : ℝ) :
    B.driftAt q (x-y) = B.driftAt q x - B.driftAt q y +
      ∫ z, χ (x * B.K q.2 (q.1,z) - y * B.K q.2 (q.1,z)) -
        (χ (x * B.K q.2 (q.1,z)) - χ (y * B.K q.2 (q.1,z))) ∂ξ.ν := by
  let F := fun (u z : ℝ) => χ (u * B.K q.2 (q.1,z)) - u * χ (B.K q.2 (q.1,z))
  have h : (∫ z, χ (x * B.K q.2 (q.1,z) - y * B.K q.2 (q.1,z)) -
        (χ (x * B.K q.2 (q.1,z)) - χ (y * B.K q.2 (q.1,z))) ∂ξ.ν) =
      (∫ z, F (x-y) z ∂ξ.ν) - ((∫ z, F x z ∂ξ.ν) - ∫ z, F y z ∂ξ.ν) := by
    have hi u : Integrable (F u) ξ.ν := B.correction_integrable q u
    rw [← integral_sub (hi x) (hi y),← integral_sub (hi (x-y)) ((hi x).sub' (hi y))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [F,sub_mul]
    ring
  rw [h]
  unfold F driftAt
  ring

theorem drift_sub (B : ξ.KernelModel) (H G : Field d Ω) (q : ST d × Ω) :
    B.drift (H-G) q = B.drift H q - B.drift G q +
      ∫ z, markDefect (scaleMark H B.K) (scaleMark G B.K) q.2 (q.1,z) ∂ξ.ν :=
  B.driftAt_sub q (H q) (G q)

omit m in
theorem scaleMark_sub (H G : Field d Ω) (R : MarkField d Ω) :
    scaleMark (H-G) R = scaleMark H R - scaleMark G R := by
  funext ω a
  exact sub_mul _ _ _

def driftValue (B : ξ.KernelModel) (H : Field d Ω) (ω : Ω) :=
  ∫ y, B.drift H (y,ω) ∂base d

theorem driftValue_meas (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    Measurable (B.driftValue H) :=
  (B.drift_predictable hp).measurable.stronglyMeasurable.integral_prod_left'.measurable

theorem difference (B : ξ.KernelModel) (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hf : B.mass H ω ≠ ∞) (hu : B.mass G ω ≠ ∞) :
    B.mass (H-G) ω ≠ ∞ ∧
    B.driftValue (H-G) ω = B.driftValue H ω - B.driftValue G ω +
      ∫ a, markDefect (scaleMark H B.K) (scaleMark G B.K) ω a ∂ξ.intensity := by
  let _ := ξ.sigmaFinite
  obtain ⟨h1,h2,h3⟩ := (B.mass_finite_iff hp ω).mp hf
  obtain ⟨g1,g2,g3⟩ := (B.mass_finite_iff hg ω).mp hu
  have hr := B.mark_pred.scaleMark hp
  have hs := B.mark_pred.scaleMark hg
  have hi : Integrable (markDefect (scaleMark H B.K) (scaleMark G B.K) ω) ((base d).prod ξ.ν) :=
    hr.defect_integrable hs h2 g2
  rw [B.mass_finite_iff (hp.sub hg),scaleMark_sub,mul_sub]
  refine ⟨⟨?_,(hr.defect_finite hs h2 g2).2,?_⟩,?_⟩
  · simp only [drift_sub]
    exact (h1.sub g1).add hi.integral_prod_left
  · have hm := (pathEnergy_ne_top_iff (B.diffusion_pred.mul hp) ω).mp h3
    have hn := (pathEnergy_ne_top_iff (B.diffusion_pred.mul hg) ω).mp g3
    exact (pathEnergy_ne_top_iff
      ((B.diffusion_pred.mul hp).sub (B.diffusion_pred.mul hg)) ω).mpr (hm.sub hn)
  · simp only [driftValue,drift_sub]
    rw [integral_add (h1.sub' g1) hi.integral_prod_left,integral_sub h1 g1,
      intensity,integral_prod _ hi]

theorem Admissible.sub (ha : B.Admissible H) (hb : B.Admissible G)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) : B.Admissible (H-G) :=
  (ha.and hb).mono fun _ h => (B.difference hp hg h.1 h.2).1

end KernelModel
end LevyIntegration.Noise
