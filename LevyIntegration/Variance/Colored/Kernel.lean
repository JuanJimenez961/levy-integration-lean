module

public import LevyIntegration.Variance.Colored.Test

@[expose] public section

/-!
# Spatial covariance from a coloring kernel

For a real kernel κ, the covariance is the integral of the product of two
translates. We use Fubini on the three spatial variables only when the
absolute integral is finite. No symmetry of κ is required.
-/

open MeasureTheory
open scoped NNReal

noncomputable section
namespace LevyIntegration

variable {d : ℕ} {κ φ ψ : Space d → ℝ}

/-- The kernel is used under integration. At a displacement where the
product fails to be integrable, the Bochner integral has value zero. -/
def covarianceKernel (κ : Space d → ℝ) (h : Space d) : ℝ :=
  ∫ z, κ z * κ (z + h)

theorem covarianceKernel_measurable (hk : Measurable κ) : Measurable (covarianceKernel κ) := by
  have hm : Measurable (fun p : Space d × Space d => κ p.2 * κ (p.2 + p.1)) :=
    (hk.comp measurable_snd).mul (hk.comp (measurable_snd.add measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- A square-integrable kernel has a finite correlation integral for every
displacement. The covariance formula itself permits singular kernels. -/
theorem covarianceKernel_integrable (hκ : MemLp κ 2) (h : Space d) :
    Integrable (fun z => κ z * κ (z + h)) :=
  hκ.integrable_mul (hκ.comp_measurePreserving (measurePreserving_add_right volume h))

/-- Translation invariance gives the displacement x - y. -/
theorem covarianceKernel_sub (κ : Space d → ℝ) (x y : Space d) :
    covarianceKernel κ (x-y) = ∫ z, κ (z-x) * κ (z-y) := by
  unfold covarianceKernel
  rw [← integral_sub_right_eq_self (fun z => κ z * κ (z + (x-y))) x]
  simp_rw [show ∀ z : Space d, z-x+(x-y) = z-y by intro z; abel]

theorem covarianceKernel_neg (κ : Space d → ℝ) (h : Space d) :
    covarianceKernel κ (-h) = covarianceKernel κ h := by
  simpa only [sub_zero, zero_sub] using
    (show covarianceKernel κ (0-h) = covarianceKernel κ (h-0) by
      rw [covarianceKernel_sub, covarianceKernel_sub]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))

/-- Absolute integrability of the product before interchanging the two tests
and the spatial variable of the driving noise. -/
def ColorFubini (κ φ ψ : Space d → ℝ) : Prop :=
  Integrable (fun p : (Space d × Space d) × Space d =>
    (φ p.1.1 * κ (p.2 - p.1.1)) * (ψ p.1.2 * κ (p.2 - p.1.2)))

/-- Absolute convolution tests in L² suffice for Fubini. -/
theorem ColorFubini.of_abs_square (hφ : Noise.ColorTest κ φ) (hψ : Noise.ColorTest κ ψ)
    (hp : MemLp (spatial (fun x => |κ x|) (fun x => |φ x|)) 2)
    (hq : MemLp (spatial (fun x => |κ x|) (fun x => |ψ x|)) 2) :
    ColorFubini κ φ ψ := by
  let F := fun p : (Space d × Space d) × Space d =>
    (φ p.1.1 * κ (p.2 - p.1.1)) * (ψ p.1.2 * κ (p.2 - p.1.2))
  have hm : Measurable F :=
    ((hφ.test.comp measurable_fst.fst).mul
      (hφ.kernel.comp (measurable_snd.sub measurable_fst.fst))).mul
    ((hψ.test.comp measurable_fst.snd).mul
      (hψ.kernel.comp (measurable_snd.sub measurable_fst.snd)))
  refine (integrable_prod_iff' (μ := volume) (ν := volume)
    (f := F) hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [hφ.defined, hψ.defined] with z hz hz'
    exact hz.mul_prod hz'
  · apply (hp.integrable_mul hq).congr
    filter_upwards with z
    simp only [F, Real.norm_eq_abs, abs_mul, Pi.mul_apply, spatial]
    exact (integral_prod_mul (fun x => |φ x| * |κ (z - x)|)
      (fun y => |ψ y| * |κ (z - y)|)).symm

/-- For nonnegative tests and a nonnegative kernel the L² condition
on the transformed tests already ensures absolute convergence. -/
theorem ColorFubini.of_nonneg (hφ : Noise.ColorTest κ φ) (hψ : Noise.ColorTest κ ψ)
    (hk : ∀ z, 0 ≤ κ z) (hp : ∀ x, 0 ≤ φ x) (hq : ∀ y, 0 ≤ ψ y) :
    ColorFubini κ φ ψ := by
  apply ColorFubini.of_abs_square hφ hψ
  · simpa only [abs_of_nonneg (hk _), abs_of_nonneg (hp _)] using hφ.square
  · simpa only [abs_of_nonneg (hk _), abs_of_nonneg (hq _)] using hψ.square

private theorem shift_product (κ φ ψ : Space d → ℝ) (q : Space d × Space d) :
    (∫ z, (φ q.1 * κ (z - q.1)) * (ψ q.2 * κ (z - q.2))) =
      φ q.1 * ψ q.2 * covarianceKernel κ (q.1 - q.2) := by
  simp_rw [mul_mul_mul_comm (φ q.1) _ (ψ q.2), integral_const_mul, covarianceKernel_sub]

/-- The real-space covariance integral is absolutely convergent. -/
theorem ColorFubini.integrable (hf : ColorFubini κ φ ψ) :
    Integrable (fun q : Space d × Space d => φ q.1 * ψ q.2 * covarianceKernel κ (q.1 - q.2)) := by
  unfold ColorFubini at hf
  simpa only [shift_product] using hf.integral_prod_left

/-- Physical-space form of the spatial inner product. -/
theorem ColorFubini.inner (hf : ColorFubini κ φ ψ) :
    (∫ z, spatial κ φ z * spatial κ ψ z) =
      ∫ x, ∫ y, φ x * ψ y * covarianceKernel κ (x-y) := by
  have hi := hf.integrable
  unfold ColorFubini at hf
  have h := (integral_prod_symm _ hf).symm.trans (integral_prod _ hf)
  simp_rw [shift_product] at h
  refine Eq.trans ?_ (h.trans (integral_prod _ hi))
  apply integral_congr_ae
  filter_upwards with z
  exact (integral_prod_mul (fun x => φ x * κ (z - x)) (fun y => ψ y * κ (z - y))).symm

namespace Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {X Y : ℝ≥0 → Ω → ℝ}

/-- Covariance of tests of the colored Lévy noise, in terms of the
displacement kernel and the common time interval. -/
theorem ColorValue.kernel_covariance (hx : ξ.ColorValue κ φ X) (hy : ξ.ColorValue κ ψ Y)
    (hf : ColorFubini κ φ ψ) (t s : ℝ≥0) :
    (∫ ω, X t ω * Y s ω ∂P) = ξ.variance.toReal * min (t:ℝ) (s:ℝ) *
      ∫ x, ∫ y, φ x * ψ y * covarianceKernel κ (x-y) := by
  rw [hx.covariance hy t s, hf.inner]

end Noise
end LevyIntegration
