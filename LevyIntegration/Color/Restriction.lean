module

public import LevyIntegration.Color.Laws

@[expose] public section

/-! # Restriction of the completed transform to time intervals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {τ : Ω → WithTop ℝ≥0} {s t : ℝ≥0}

omit m in
theorem upTo_nested (hst : s ≤ t) (H : Field d Ω) :
    upTo s (upTo t H) = upTo s H := by
  funext z
  unfold upTo indicator
  split
  · rename_i h
    exact ite_eq_left ⟨h.1,h.2.trans (by exact_mod_cast hst)⟩
  · rfl

omit m in
theorem upTo_mul_right (t : ℝ≥0) (H G : Field d Ω) :
    upTo t (G*H) = G * upTo t H := by
  rw [mul_comm,upTo_mul_left,mul_comm]

omit m in
theorem stopAt_mul_one (τ : Ω → WithTop ℝ≥0) (H : Field d Ω) :
    stopAt τ 1 * H = stopAt τ H := by
  funext z
  simp only [Pi.mul_apply,stopAt,indicator,Pi.one_apply]
  split <;> simp

omit m in
theorem upTo_mul_one (t : ℝ≥0) (H : Field d Ω) : upTo t 1 * H = upTo t H := by
  rw [← upTo_mul_left,one_mul]

theorem ColorLimit.upTo (hc : ColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) (t : ℝ≥0) :
    ColorLimit ξ κ (upTo t H) (upTo t G) := by
  have hp : ξ.Predictable 1 := ⟨measurable_const,measurable_const⟩
  have ht : TimeField (Noise.upTo t (1 : Field d Ω)) := fun _ _ _ _ => rfl
  have hb : PathDominated P (Noise.upTo t 1 * H) H := by
    rw [upTo_mul_one]
    exact ae_of_all _ fun _ => ⟨1,fun _ => by rw [one_mul]; exact abs_indicator_le _ _ _⟩
  simpa only [upTo_mul_one] using hc.mul W hk hκ (hp.upTo t) ht hb

theorem ColorLimit.stopAt (hc : ColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) (hτ : IsStoppingTime ξ.F τ) :
    ColorLimit ξ κ (Noise.stopAt τ H) (Noise.stopAt τ G) := by
  have hp : ξ.Predictable 1 := ⟨measurable_const,measurable_const⟩
  have ht : TimeField (Noise.stopAt τ (1 : Field d Ω)) := fun _ _ _ _ => rfl
  have hb : PathDominated P (Noise.stopAt τ 1 * H) H := by
    rw [stopAt_mul_one]
    exact ae_of_all _ fun _ => ⟨1,fun _ => by rw [one_mul]; exact abs_indicator_le _ _ _⟩
  simpa only [stopAt_mul_one] using hc.mul W hk hκ (hp.stopAt hτ) ht hb

/-- The local original-field domain on each bounded time interval. -/
def LocallyTested (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) :=
  ∀ t, TestedIntegrable ξ κ (upTo t H)

/-- A single predictable spatial transform on the half-line. -/
structure LocalColorLimit (ξ : Noise d P) (κ : Space d → ℝ) (H G : Field d Ω) : Prop where
  source : ξ.Predictable H
  target : ξ.Predictable G
  restriction : ∀ t, ColorLimit ξ κ (upTo t H) (upTo t G)

theorem LocalColorLimit.tested (hc : LocalColorLimit ξ κ H G) : LocallyTested ξ κ H :=
  fun t => (hc.restriction t).tested

theorem LocalColorLimit.finite (hc : LocalColorLimit ξ κ H G) : LocallyFiniteEnergy G P :=
  fun t => (hc.restriction t).finite

theorem LocalColorLimit.mul (hc : LocalColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) {L : Field d Ω} (hl : ξ.Predictable L)
    (hL : TimeField L) (hb : ∀ t, PathDominated P (upTo t (L*H)) (upTo t H)) :
    LocalColorLimit ξ κ (L*H) (L*G) := by
  refine ⟨hl.mul hc.source,hl.mul hc.target,fun t => ?_⟩
  rw [upTo_mul_right,upTo_mul_right]
  exact (hc.restriction t).mul W hk hκ hl hL (by rw [← upTo_mul_right]; exact hb _)

theorem LocalColorLimit.stopAt (hc : LocalColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (hk : Measurable κ) (hκ : Integrable κ) (hτ : IsStoppingTime ξ.F τ) :
    LocalColorLimit ξ κ (Noise.stopAt τ H) (Noise.stopAt τ G) := by
  have he (t : ℝ≥0) (U : Field d Ω) : upTo t (Noise.stopAt τ U) = Noise.stopAt τ (upTo t U) := by
    funext z
    simp only [Noise.stopAt,upTo,indicator]
    split_ifs <;> rfl
  refine ⟨hc.source.stopAt hτ,hc.target.stopAt hτ,fun t => ?_⟩
  rw [he,he]
  exact (hc.restriction t).stopAt W hk hκ hτ

end GaussianWhite
end LevyIntegration.Noise
