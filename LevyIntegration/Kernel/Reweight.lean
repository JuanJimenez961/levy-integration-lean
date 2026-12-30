module

public import LevyIntegration.Kernel.Specialization

@[expose] public section

/-! # Associativity with any predictable weight on the underlying kernel -/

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

/-- Move a factor into the model. This requires no global integrability of
the factor. The drift uses the truncation of the new jump sizes. -/
def weighted (B : ξ.KernelModel) (hp : ξ.Predictable H) : ξ.KernelModel where
  W := B.W
  b := B.drift H
  σ := B.σ * H
  K := scaleMark H B.K
  drift_pred := B.drift_predictable hp
  diffusion_pred := B.diffusion_pred.mul hp
  mark_pred := B.mark_pred.scaleMark hp
  levy q := B.jumpRate_finite q (H q)

theorem weighted_drift (B : ξ.KernelModel) (hp : ξ.Predictable H) (q : ST d × Ω) (x : ℝ) :
    (B.weighted hp).driftAt q x = B.driftAt q (x*H q) := by
  rw [B.driftAt_scale q x (H q),mul_comm x (B.driftAt q _)]
  rfl

theorem weighted_rate (B : ξ.KernelModel) (hp : ξ.Predictable H) (q : ST d × Ω) (x : ℝ) :
    (B.weighted hp).rate q x = B.rate q (x*H q) := by
  rw [rate,rate,weighted_drift]
  have hj : (B.weighted hp).jumpRate q x = B.jumpRate q (x*H q) := by
    simp only [jumpRate,mul_assoc]
    rfl
  rw [hj]
  change _ + markSquare (B.σ q * H q * x) = _
  rw [mul_assoc,mul_comm (H q) x]

theorem weighted_mass (B : ξ.KernelModel) (hp : ξ.Predictable H) (G : Field d Ω) :
    (B.weighted hp).mass G = B.mass (G*H) := by
  funext ω
  simp only [mass,weighted_rate,Pi.mul_apply]

theorem weighted_admissible (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    (B.weighted hp).Admissible G ↔ B.Admissible (G*H) := by rw [Admissible,weighted_mass]; rfl

theorem weighted_integral (B : ξ.KernelModel) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    (B.weighted hp).IsIntegral G I ↔ B.IsIntegral (G*H) I := by
  have he : (B.weighted hp).driftValue G = B.driftValue (G*H) := by
    funext ω
    simp only [driftValue,drift,weighted_drift,Pi.mul_apply]
  have hj : scaleMark G (B.weighted hp).K = scaleMark (G*H) B.K := by
    funext ω a
    exact (mul_assoc _ _ _).symm
  have hz : (B.weighted hp).σ * G = B.σ * (G*H) := mul_right_comm B.σ H G |>.trans
    (mul_assoc B.σ G H)
  constructor
  · intro hi
    obtain ⟨M,Z,hm,hg',h⟩ := hi.split
    rw [he] at h
    rw [hj] at hm
    rw [hz] at hg'
    exact ⟨hg.mul hp,(B.weighted_admissible hp).mp hi.admissible,M,Z,hm,hg',h⟩
  intro hi
  obtain ⟨M,Z,hm,hg',h⟩ := hi.split
  rw [← he] at h
  rw [← hj] at hm
  rw [← hz] at hg'
  exact ⟨hg,(B.weighted_admissible hp).mpr hi.admissible,M,Z,hm,hg',h⟩

theorem weighted_process (B : ξ.KernelModel) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    (B.weighted hp).IsProcess G X ↔ B.IsProcess (G*H) X := by
  have h (t) : (B.weighted hp).IsIntegral (upTo t G) (X t) ↔
      B.IsIntegral (upTo t (G*H)) (X t) := by
    rw [upTo_mul_left,B.weighted_integral hp (hg.upTo t)]
  exact ⟨fun hx => ⟨hg.mul hp,fun t => (h t).mp (hx.value t)⟩,
    fun hx => ⟨hg,fun t => (h t).mpr (hx.value t)⟩⟩

end KernelModel
end LevyIntegration.Noise
