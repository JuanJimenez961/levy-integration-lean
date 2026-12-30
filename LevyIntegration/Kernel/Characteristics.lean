module

public import LevyIntegration.Kernel.Matrix
public import LevyIntegration.Kernel.Decomposition

@[expose] public section

/-! # Semimartingale characteristics with predictable drift, variance and jump kernel -/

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
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

variable [Fintype ι] {φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞}

/-- Apply the scaled marks of every coordinate together, then remove the zero vector. -/
def compensator (B : ξ.KernelModel) (F : ι → Field d Ω) (ω : Ω) :=
  jumpImage ξ.intensity (fun i => scaleMark (F i) B.K) ω

theorem compensator_formula (B : ξ.KernelModel) (hp : ∀ i, ξ.Predictable (F i))
    (h : ξ.PredictableTest φ) (ω : Ω) :
    (∫⁻ p, φ ((p.1,ω),p.2) ∂B.compensator F ω) =
      ∫⁻ y, ∫⁻ z, offZero φ ((y.1.toNNReal,ω),fun i => F i (y,ω) * B.K ω (y,z))
        ∂ξ.ν ∂base d :=
  jumpImage_formula (fun i => B.mark_pred.scaleMark (hp i)) h ω

theorem isJumpCompensator (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.IsJumpCompensator V (B.compensator F) :=
  isJumpCompensator_jumpImage (fun i => B.mark_pred.scaleMark (hv i).predictable)
    (vectorPath_jumps hv hr)

/-- The drift uses coordinatewise truncation at one. The covariance
density integrates the products of the two scaled Gaussian fields. -/
theorem characteristics (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.HasCharacteristics V (B.driftProcess ∘ F)
      (fun i j => bracket (B.σ*F i) (B.σ*F j)) (B.compensator F) := by
  have hp (i) := B.diffusion_pred.mul (hv i).predictable
  have he (i) := (hv i).locally.energy (hv i).predictable
  refine ⟨fun i => (hv i).decomposition (hr i),isJumpCompensator hv hr,
    fun i j => bracket_predictable (hp i) (hp j),fun _ _ => bracket_zero _ _,
    ?_,fun i j => bracket_regular (hp i) (hp j) (he i) (he j),
    bracket_psd hp he,fun T hT => ⟨_,rawCovariation hv hr hT,?_⟩⟩
  · intro i j
    funext t ω
    simp only [bracket,mul_comm]
  · filter_upwards [continuousBracket_spec hv hT.le] with ω hω
    exact fun i j => (hω i j).2

end KernelModel
end LevyIntegration.Noise
