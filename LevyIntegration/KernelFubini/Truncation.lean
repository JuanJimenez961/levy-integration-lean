module

public import LevyIntegration.KernelFubini.Split
public import LevyIntegration.Kernel.Integral

@[expose] public section

/-! # Predictable truncations for varying jump kernels -/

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
variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α} {V : α → Field d Ω}

/-- A choice of compensated mark. The discrepancy from canonical
truncation must be integrable at each space–time point. -/
structure Truncation (B : ξ.KernelModel) (R : MarkField d Ω) : Prop where
  predictable : ξ.RealPredictable R
  correction : ∀ q : ST d × Ω, Integrable (fun z =>
    R q.2 (q.1,z) - χ (B.K q.2 (q.1,z))) ξ.ν

def adjusted (B : ξ.KernelModel) (R : MarkField d Ω) : Field d Ω :=
  fun q => B.b q + ∫ z, R q.2 (q.1,z) - χ (B.K q.2 (q.1,z)) ∂ξ.ν

theorem canonical_truncation (B : ξ.KernelModel) : B.Truncation (clipped B.K) :=
  ⟨B.mark_pred.clipped,fun _ => by simp [clipped]⟩

@[simp] theorem adjusted_clipped (B : ξ.KernelModel) : B.adjusted (clipped B.K) = B.b := by
  funext q
  simp [adjusted,clipped]

theorem Truncation.adjusted_predictable (h : B.Truncation R) : ξ.Predictable (B.adjusted R) :=
  B.drift_pred.add (h.predictable.difference B.mark_pred.clipped).integral_marks

theorem Truncation.identity (h : B.Truncation R) (q : ST d × Ω) (x : ℝ) :
    B.driftAt q x = B.adjusted R q * x +
      ∫ z, χ (x * B.K q.2 (q.1,z)) - x * R q.2 (q.1,z) ∂ξ.ν := by
  have he : (fun z => χ (x * B.K q.2 (q.1,z)) - x * R q.2 (q.1,z)) =
      (fun z => (χ (x * B.K q.2 (q.1,z)) - x * χ (B.K q.2 (q.1,z))) -
        x * (R q.2 (q.1,z) - χ (B.K q.2 (q.1,z)))) := by
    funext z
    ring
  rw [he,integral_sub (B.correction_integrable q x) ((h.correction q).const_mul x),
    integral_const_mul,driftAt,adjusted]
  ring

omit m in
theorem scale_difference (H : Field d Ω) (R S : MarkField d Ω) :
    scaleMark H (R-S) = scaleMark H R - scaleMark H S :=
  funext fun _ => funext fun _ => mul_sub _ _ _

theorem Truncation.drift_integral (h : B.Truncation R)
    (hd : Integrable (fun y => B.adjusted R (y,ω) * H (y,ω)) (base d))
    (hc : Integrable ((clipped (scaleMark H B.K) - scaleMark H R) ω) ξ.intensity) :
    Integrable (fun y => B.drift H (y,ω)) (base d) ∧
      B.driftValue H ω = (∫ y, B.adjusted R (y,ω) * H (y,ω) ∂base d) +
        ∫ a, (clipped (scaleMark H B.K) - scaleMark H R) ω a ∂ξ.intensity := by
  have := ξ.sigmaFinite
  rw [intensity] at hc
  simp only [driftValue,drift,h.identity]
  refine ⟨hd.add hc.integral_prod_left,?_⟩
  rw [intensity,integral_prod _ hc]
  exact integral_add hd hc.integral_prod_left

theorem Truncation.integral_of_correction (h : B.Truncation R) (hp : ξ.Predictable H)
    (hi : ξ.LocalCompensated (scaleMark H R) I)
    (ht : ∀ᵐ ω ∂P, ξ.markMass cutSquare (scaleMark H B.K) ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, Integrable ((clipped (scaleMark H B.K)-scaleMark H R) ω) ξ.intensity)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => B.adjusted R (y,ω) * H (y,ω)) (base d))
    (hg : B.W.LocalIntegral (B.σ * H) J) :
    B.IsIntegral H (fun ω => (∫ y, B.adjusted R (y,ω) * H (y,ω) ∂base d) +
      (∫ a, scaleMark H (B.K-R) ω a ∂ξ.N ω) + I ω + J ω) := by
  simp only [scale_difference]
  have hm := hi.change_truncation_of_correction (B.mark_pred.scaleMark hp) ht hc
  have he := (hd.and hc).mono fun _ hω => h.drift_integral hω.1 hω.2
  refine ⟨hp,(B.admissible_iff hp).mpr ⟨he.mono fun _ hω => hω.1,hm.finite,hg.finite⟩,
    _,_,hm,hg,?_⟩
  filter_upwards [he] with ω hω
  simp only [Pi.add_apply,hω.2]
  abel

/-- Use any compensated/raw decomposition with finite pathwise energy,
integrable remainder and integrable corrected drift. -/
theorem Truncation.integral (h : B.Truncation R) (hp : ξ.Predictable H)
    (hi : ξ.LocalCompensated (scaleMark H R) I)
    (hl : ∀ᵐ ω ∂P, Integrable (scaleMark H (B.K-R) ω) ξ.intensity)
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => B.adjusted R (y,ω) * H (y,ω)) (base d))
    (hg : B.W.LocalIntegral (B.σ * H) J) :
    B.IsIntegral H (fun ω => (∫ y, B.adjusted R (y,ω) * H (y,ω) ∂base d) +
      (∫ a, scaleMark H (B.K-R) ω a ∂ξ.N ω) + I ω + J ω) := by
  rw [scale_difference] at hl
  have ht := (hi.finite.and hl).mono fun ω hω =>
    (B.mark_pred.scaleMark hp).split_integrable ((hi.predictable.square_path_iff ω).mp hω.1) hω.2
  exact h.integral_of_correction hp hi (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2) hd hg

theorem Truncation.integral_L2 (h : B.Truncation R) (hp : ξ.Predictable H)
    (hi : ξ.CompensatedL2 (scaleMark H R) I)
    (hf : MemLp (uncurry (scaleMark H R)) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry (scaleMark H (B.K-R))) (P.prod ξ.intensity))
    (hd : ∀ᵐ ω ∂P, Integrable (fun y => B.adjusted R (y,ω) * H (y,ω)) (base d))
    (hg : B.W.Integral (B.σ * H) J) :
    B.IsIntegral H (fun ω => (∫ y, B.adjusted R (y,ω) * H (y,ω) ∂base d) +
      (∫ a, scaleMark H (B.K-R) ω a ∂ξ.N ω) + I ω + J ω) := by
  have := ξ.isProbability
  have hq := h.predictable.scaleMark hp
  exact h.integral hp (hi.localCompensated hq (hq.square_finite hf))
    hl.prod_right_ae hd hg.localIntegral

end KernelModel
end LevyIntegration.Noise
