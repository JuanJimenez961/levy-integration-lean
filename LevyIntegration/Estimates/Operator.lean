module

public import LevyIntegration.Estimates.Isometry
import all LevyIntegration.Variance.Operator

@[expose] public section

/-! # The continuous linear mixed Itô integral -/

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

/-- The two summands act on the very same predictable class. -/
def integralL2 (B : ξ.MixedBasis) (hw : ξ.White) : ξ.predictableL2 →L[ℝ] Lp ℝ 2 P :=
  hw.integralL2 + B.σ • B.white.op.toContinuousLinearMap

theorem integralL2_eq (B : ξ.MixedBasis) (hw : ξ.White) (f : ξ.predictableL2)
    (hp : ξ.Predictable H) (he : H =ᵐ[(base d).prod P] f.val) :
    B.IsIntegral H (B.integralL2 hw f) := by
  have hj := hw.integralL2_eq f hp he
  have hg : B.white.Integral H (B.white.op f) := ⟨hp,f,he,EventuallyEq.rfl⟩
  apply (of_components hp hj (hg.localIntegral.smul B.σ)).congr
  exact ((EventuallyEq.refl (ae P) (⇑(hw.integralL2 f))).add
    (Lp.coeFn_smul B.σ (B.white.op f)).symm).trans (Lp.coeFn_add _ _).symm

theorem integralL2_inner (B : ξ.MixedBasis) (hw : ξ.White) (f g : ξ.predictableL2) :
    inner ℝ (B.integralL2 hw f) (B.integralL2 hw g) =
      B.varianceRate * inner ℝ f g := by
  obtain ⟨H,hH,he⟩ := f.property
  obtain ⟨G,hG,hf⟩ := g.property
  change _ = B.varianceRate * inner ℝ f.val g.val
  rw [L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  rw [(B.integralL2_eq hw f hH he).covariance (B.integralL2_eq hw g hG hf) hw
    (l2_energy hH he) (l2_energy hG hf)]
  exact congrArg (B.varianceRate * ·) (integral_congr_ae (he.mul hf))

theorem norm_integralL2 (B : ξ.MixedBasis) (hw : ξ.White) (f : ξ.predictableL2) :
    ‖B.integralL2 hw f‖ = Real.sqrt B.varianceRate * ‖f‖ := by
  have h := B.integralL2_inner hw f f
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul B.varianceRate_nonneg] using
    congrArg Real.sqrt h

end MixedBasis
end LevyIntegration.Noise
