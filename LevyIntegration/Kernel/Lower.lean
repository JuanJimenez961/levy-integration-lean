module

public import LevyIntegration.Kernel.Orientation

@[expose] public section

/-! # Two-sided characteristic estimates for the Daniell mean -/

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

private theorem cap_sum (x y : ℝ≥0∞) :
    min 1 (x+y) ≤ min 1 x + min 1 y := by
  rcases le_total 1 x with hx | hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 y with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right hx,min_eq_right hy]
  exact min_le_right _ _

theorem cap_split (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.cap H ≤ B.driftCap H + ξ.markCap cutSquare (scaleMark H B.K) + capEnergy (B.σ * H) P := by
  have hm := (B.mark_pred.scaleMark hp).markMass cutSquare_meas
  have he := measurable_pathEnergy (B.diffusion_pred.mul hp)
  unfold cap driftCap markCap capEnergy
  rw [← lintegral_add_right _ (measurable_const.min hm),
    ← lintegral_add_right _ (measurable_const.min he)]
  refine lintegral_mono fun ω => ?_
  rw [B.mass_split hp]
  exact (cap_sum _ _).trans (add_le_add (cap_sum _ _) le_rfl)

def reverseBound (x : ℝ≥0∞) :=
  x + jumpBound (800*x) + energyBound (100*x) + 800*x + 100*x

theorem reverseBound_mono : Monotone reverseBound := by
  intro _ _ h
  have h₁ := mul_le_mul' (le_refl (800:ℝ≥0∞)) h
  have h₂ := mul_le_mul' (le_refl (100:ℝ≥0∞)) h
  exact add_le_add (add_le_add (add_le_add (add_le_add h (jumpBound_mono h₁))
    (energyBound_mono h₂)) h₁) h₂

theorem reverseBound_limit {u : ℕ → ℝ≥0∞} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => reverseBound (u n)) atTop (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.const_mul (a := 800) h (.inr (by norm_num))
  have h₂ := ENNReal.Tendsto.const_mul (a := 100) h (.inr (by norm_num))
  rw [mul_zero] at h₁ h₂
  simpa only [reverseBound,zero_add] using
    (((h.add (jumpBound_limit h₁)).add (energyBound_tendsto h₂)).add h₁).add h₂

theorem simple_cap_le (B : ξ.KernelModel) (hw : B.FiniteWindows) (hs : ξ.SimpleField H) :
    B.cap H ≤ reverseBound ((B.rule hw).mean H) :=
  (B.cap_split hs.1).trans (add_le_add (add_le_add (B.cap_drift hw hs)
    (B.cap_jump hw hs)) (B.cap_gaussian hw hs))

/-- Controls the full characteristic without assuming finiteness or
integrability of the target. Inward approximation handles the hard cutoff. -/
theorem cap_le (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H) :
    B.cap H ≤ reverseBound ((B.rule hw).mean H) := by
  obtain ⟨F,hf,hb,_,ht⟩ := ξ.simple_dominated hp
  refine (B.cap_fatou (fun n => (hf n).1) hb ht).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently)
  exact (B.simple_cap_le hw (hf n)).trans (reverseBound_mono ((B.rule hw).mean_mono (hb n)))

theorem mean_tendsto_iff (B : ξ.KernelModel) (hw : B.FiniteWindows)
    {F : ℕ → Field d Ω} (hf : ∀ n, ξ.Predictable (F n)) :
    Tendsto (fun n => (B.rule hw).mean (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => B.cap (F n)) atTop (𝓝 0) :=
  ⟨fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (reverseBound_limit h) (fun _ => bot_le) (fun n => B.cap_le hw (hf n)),B.mean_limit hw⟩

end KernelModel
end LevyIntegration.Noise
