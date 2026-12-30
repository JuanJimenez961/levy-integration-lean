module

public import LevyIntegration.Estimates.Product
public import LevyIntegration.Mixed.Maximal

@[expose] public section

/-! # The exact isometry for centered finite-variance mixed Lévy noise -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

/-- Variance per unit volume when the jump basis is centered with finite
second moment. The proofs using this quantity explicitly require `ξ.White`. -/
def varianceRate (B : ξ.MixedBasis) := ξ.variance.toReal + B.σ ^ 2

theorem varianceRate_nonneg (B : ξ.MixedBasis) : 0 ≤ B.varianceRate :=
  add_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

theorem exists_L2 (B : ξ.MixedBasis) (hw : ξ.White) (hp : ξ.Predictable H)
    (he : fieldEnergy H P ≠ ∞) : ∃ I, B.IsIntegral H I := by
  obtain ⟨J,_,hj,_⟩ := hw.exists_integral hp he
  obtain ⟨K,hk⟩ := B.white.exists_integral hp he
  exact ⟨_,of_components hp hj (hk.localIntegral.smul B.σ)⟩

theorem IsIntegral.split_L2 (hi : B.IsIntegral H I) (he : fieldEnergy H P ≠ ∞) :
    ∃ U V, ξ.IsIntegral H U ∧ B.white.Integral H V ∧ I = U + B.σ • V := by
  obtain ⟨U,_,hu,_,_⟩ := hi.components
  obtain ⟨V,hv⟩ := B.white.exists_integral hi.predictable he
  have h := hi.unique (of_components hi.predictable hu (hv.localIntegral.smul B.σ))
  refine ⟨I-B.σ • V,V,⟨hu.1,hu.2.congr_right ?_⟩,hv,(sub_add_cancel _ _).symm⟩
  simpa only [Pi.add_apply,Pi.sub_apply,add_sub_cancel_right] using
    (h.symm.sub (EventuallyEq.refl (ae P) (B.σ • V)))

theorem IsIntegral.memLp (hi : B.IsIntegral H I) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) : MemLp I 2 P := by
  obtain ⟨U,V,hu,hv,h⟩ := hi.split_L2 he
  rw [h]
  exact (hw.memLp hi.predictable he hu).add (hv.memLp.const_smul _)

theorem IsIntegral.mean_zero (hi : B.IsIntegral H I) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) : (∫ ω, I ω ∂P) = 0 := by
  have := ξ.isProbability
  obtain ⟨U,V,hu,hv,h⟩ := hi.split_L2 he
  have hf := (hw.memLp hi.predictable he hu).integrable (by norm_num)
  have hg := hv.memLp.integrable (by norm_num)
  simp only [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_add hf (hg.const_mul _),integral_const_mul,hw.mean_zero hi.predictable he hu,
    hv.mean_zero,mul_zero,add_zero]

theorem IsIntegral.covariance (hi : B.IsIntegral H I) (hj : B.IsIntegral G J) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) (hf : fieldEnergy G P ≠ ∞) :
    (∫ ω, I ω * J ω ∂P) = B.varianceRate * ∫ z, H z * G z ∂(base d).prod P := by
  obtain ⟨U,V,hu,hv,h⟩ := hi.split_L2 he
  obtain ⟨K,L,hk,hl,h'⟩ := hj.split_L2 hf
  have hp := hi.predictable
  have hq := hj.predictable
  have hU := hw.memLp hp he hu
  have hK := hw.memLp hq hf hk
  have h₁ := hv.orthogonal ((hw.integral_iff hq hf).mp hk) hq.jump (hw.finite_energy hq hf)
  have h₂ := hl.orthogonal ((hw.integral_iff hp he).mp hu) hp.jump (hw.finite_energy hp he)
  have hid (ω) : I ω * J ω = U ω * K ω + B.σ * (V ω * K ω) +
      B.σ * (L ω * U ω) + B.σ ^ 2 * (V ω * L ω) := by
    simp only [h,h',Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₃ : Integrable (fun ω => U ω * K ω) P := hU.integrable_mul hK
  have h₄ : Integrable (fun ω => B.σ * (V ω * K ω)) P :=
    (hv.memLp.integrable_mul hK).const_mul _
  have h₅ : Integrable (fun ω => B.σ * (L ω * U ω)) P :=
    (hl.memLp.integrable_mul hU).const_mul _
  have h₆ : Integrable (fun ω => B.σ ^ 2 * (V ω * L ω)) P :=
    (hv.memLp.integrable_mul hl.memLp).const_mul _
  simp_rw [hid]
  erw [integral_add ((h₃.add h₄).add h₅) h₆,integral_add (h₃.add h₄) h₅,
    integral_add h₃ h₄,integral_const_mul,integral_const_mul,integral_const_mul,
    h₁,h₂,hv.covariance hl,hw.covariance hp hq he hf hu hk]
  unfold varianceRate
  ring

theorem IsIntegral.second_moment (hi : B.IsIntegral H I) (hw : ξ.White)
    (he : fieldEnergy H P ≠ ∞) :
    (∫ ω, I ω ^ 2 ∂P) = B.varianceRate * ∫ z, H z ^ 2 ∂(base d).prod P := by
  simpa only [sq] using hi.covariance hi hw he he

end MixedBasis
end LevyIntegration.Noise
