module

public import LevyIntegration.Variance.Colored.Test

@[expose] public section

/-!
# A sufficient condition for spatial tests

If the kernel is in L², every measurable L¹ function can be tested.
For an L¹ kernel the same holds for measurable L² functions. A weighted
Cauchy–Schwarz estimate gives absolute convergence almost everywhere
and Young's L¹–L² bound.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {κ φ : Space d → ℝ}

/-- The squared kernel translated by the integration variable has constant mass. -/
private theorem weighted_square_integrable (hk : Measurable κ) (hf : Measurable φ)
    (hκ : MemLp κ 2) (hφ : Integrable φ) :
    Integrable (fun p : Space d × Space d => |φ p.2| * κ (p.1 - p.2) ^ 2)
      (volume.prod volume) := by
  have hm : Measurable (fun p : Space d × Space d => |φ p.2| * κ (p.1 - p.2) ^ 2) :=
    (continuous_abs.measurable.comp (hf.comp measurable_snd)).mul ((hk.comp (measurable_fst.sub measurable_snd)).pow_const _)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun x => (hκ.integrable_sq.comp_sub_right x).const_mul |φ x|), ?_⟩
  have he (x : Space d) : (∫ y, ‖|φ x| * κ (y-x)^2‖) = |φ x| * ∫ y, κ y ^ 2 := by
    have hn (y) : ‖|φ x| * κ (y-x)^2‖ = |φ x| * κ (y-x)^2 := Real.norm_of_nonneg (by positivity)
    simp_rw [hn]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => κ y ^ 2) x]
  exact (hφ.abs.mul_const _).congr (ae_of_all _ fun x => (he x).symm)

/-- Weighted Cauchy–Schwarz, with no division by the test function. -/
private theorem weighted_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g)
    (h : Integrable (fun x => |f x| * (g x)^2) μ) :
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, |f x| ∂μ) * ∫ x, |f x| * (g x)^2 ∂μ := by
  have hi : Integrable (fun x => f x * g x) μ := by
    refine (hf.abs.add h).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    rw [← mul_one_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (g x), sq_nonneg (|g x| - 1)]) (abs_nonneg _)
  refine ⟨hi, ?_⟩
  let A := ∫ x, |f x| ∂μ
  let I := ∫ x, f x * g x ∂μ
  let B := ∫ x, |f x| * (g x)^2 ∂μ
  change I ^ 2 ≤ A * B
  rcases (integral_nonneg (μ := μ) (fun x => abs_nonneg (f x))).eq_or_lt with hA | hA
  · have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg (f x))
      hf.abs).mp hA.symm
    have hz : I = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [he] with x hx
      simp only [Pi.zero_apply, abs_eq_zero] at hx
      simp [hx]
    rw [hz, show A = 0 from hA.symm, zero_mul]
    norm_num
  · have hbound (a b : ℝ) : (2*a*b) * I ≤ b^2 * A + a^2 * B := by
      unfold A I B
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hf.abs.const_mul _) (h.const_mul _)]
      refine integral_mono (hi.const_mul _) ((hf.abs.const_mul _).add (h.const_mul _)) ?_
      intro x
      dsimp only
      rcases le_total 0 (f x) with hx | hx
      · rw [abs_of_nonneg hx]
        nlinarith only [mul_nonneg hx (sq_nonneg (b - a * g x))]
      · rw [abs_of_nonpos hx]
        nlinarith only [mul_nonneg (neg_nonneg.mpr hx) (sq_nonneg (b + a * g x))]
    apply le_of_mul_le_mul_left _ (show 0 < A from hA)
    nlinarith only [hbound A I]

/-- Young's inequality in squared form, with absolute convergence of the
defining integral for almost every spatial point. -/
theorem spatial_young (hk : Measurable κ) (hf : Measurable φ)
    (hκ : MemLp κ 2) (hφ : Integrable φ) :
    (∀ᵐ y, Integrable (fun x => φ x * κ (y-x))) ∧
    MemLp (spatial κ φ) 2 ∧
    (∫ y, spatial κ φ y ^ 2) ≤ (∫ x, |φ x|)^2 * ∫ y, κ y ^ 2 := by
  have h := weighted_square_integrable hk hf hκ hφ
  let B := fun y => ∫ x, |φ x| * κ (y-x)^2
  have hb : Integrable B := h.integral_prod_left
  have he : ∀ᵐ y, Integrable (fun x => φ x * κ (y-x)) ∧
      (spatial κ φ y)^2 ≤ (∫ x, |φ x|) * B y := by
    filter_upwards [h.prod_right_ae] with y hy
    exact weighted_cauchy hφ (hk.comp (measurable_const.sub measurable_id)) hy
  have hi : Integrable (fun y => spatial κ φ y ^ 2) := by
    refine (hb.const_mul (∫ x, |φ x|)).mono'
      ((spatial_measurable hk hf).pow_const _).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy.2
  refine ⟨he.mono fun _ h' => h'.1,
    (memLp_two_iff_integrable_sq (spatial_measurable hk hf).aestronglyMeasurable).mpr hi, ?_⟩
  refine (integral_mono_ae hi (hb.const_mul (∫ x, |φ x|)) (he.mono fun _ h' => h'.2)).trans_eq ?_
  have htotal : (∫ y, B y) = (∫ x, |φ x|) * ∫ y, κ y ^ 2 := by
    unfold B
    rw [integral_integral_swap (f := fun y x => |φ x| * κ (y-x)^2) h]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun y => κ y ^ 2)]
    exact integral_mul_const _ _
  rw [integral_const_mul, htotal, pow_two, mul_assoc]

/-- The change of variables `x ↦ y - x` exchanges the two factors. -/
theorem spatial_comm (κ φ : Space d → ℝ) : spatial κ φ = spatial φ κ := by
  funext y
  unfold spatial
  rw [← integral_sub_left_eq_self (fun x => φ x * κ (y-x)) volume y]
  simp only [sub_sub_cancel, mul_comm]

/-- Young's estimate with the L¹ hypothesis on the coloring kernel. -/
theorem spatial_young_left (hk : Measurable κ) (hf : Measurable φ)
    (hκ : Integrable κ) (hφ : MemLp φ 2) :
    (∀ᵐ y, Integrable (fun x => φ x * κ (y-x))) ∧
    MemLp (spatial κ φ) 2 ∧
    (∫ y, spatial κ φ y ^ 2) ≤ (∫ x, |κ x|)^2 * ∫ y, φ y ^ 2 := by
  obtain ⟨hd,hs,hbound⟩ := spatial_young hf hk hφ hκ
  rw [spatial_comm κ φ]
  refine ⟨?_,hs,hbound⟩
  filter_upwards [hd] with y hy
  simpa only [sub_sub_cancel, mul_comm] using hy.comp_sub_left y

namespace Noise

/-- Every measurable L¹ test belongs to the domain of an L² coloring kernel. -/
theorem ColorTest.of_integrable (hk : Measurable κ) (hf : Measurable φ)
    (hκ : MemLp κ 2) (hφ : Integrable φ) : ColorTest κ φ := by
  obtain ⟨hd,hs,_⟩ := spatial_young hk hf hκ hφ
  exact ⟨hk,hf,hd,hs⟩

/-- In particular one can evaluate the noise on sets of finite volume. -/
theorem ColorTest.indicator (hk : Measurable κ) (hκ : MemLp κ 2)
    {B : Set (Space d)} (hB : MeasurableSet B) (hfin : volume B ≠ ∞) :
    ColorTest κ (B.indicator (fun _ => (1:ℝ))) :=
  ColorTest.of_integrable hk (measurable_const.indicator hB) hκ
    ((integrable_indicator_iff hB).mpr (integrableOn_const hfin))

/-- Every measurable L² test is allowed when the coloring kernel belongs to L¹. -/
theorem ColorTest.of_integrable_kernel (hk : Measurable κ) (hf : Measurable φ)
    (hκ : Integrable κ) (hφ : MemLp φ 2) : ColorTest κ φ := by
  obtain ⟨hd,hs,_⟩ := spatial_young_left hk hf hκ hφ
  exact ⟨hk,hf,hd,hs⟩

/-- Finite-volume indicator tests for L¹ kernels. -/
theorem ColorTest.indicator_of_integrable_kernel (hk : Measurable κ) (hκ : Integrable κ)
    {B : Set (Space d)} (hB : MeasurableSet B) (hfin : volume B ≠ ∞) :
    ColorTest κ (B.indicator (fun _ => (1:ℝ))) :=
  ColorTest.of_integrable_kernel hk (measurable_const.indicator hB) hκ
    (memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr hfin))

end Noise
end LevyIntegration
