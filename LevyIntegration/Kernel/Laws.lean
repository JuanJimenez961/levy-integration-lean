module

public import LevyIntegration.Kernel.Normalization

@[expose] public section

/-! # Stochastic integral laws without any uniform assumption on windows -/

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

theorem normalized_local (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    B.normalizedRule.LocallyIntegrable (H/B.normalizer) ↔ B.LocallyAdmissible H := by
  rw [normalizedRule,B.normalized.local_iff _ (hp.div B.normalizer_pred)]
  refine forall_congr' fun t => ?_
  rw [normalized,weighted_admissible,← upTo_mul_left,cancel_normalizer]

theorem laws (B : ξ.KernelModel) : ξ.IntegralLaws B.IsIntegral where
  predictable hi := hi.predictable
  measurable hi := hi.measurable
  congr hi he := hi.congr he
  zero := by
    have hz : 0 / B.normalizer = 0 := funext fun _ => zero_div _
    rw [← B.normalized_integral,hz]
    exact B.normalized_regular.laws.zero
  add := by
    intro H G I J hi hj
    have he : (H+G) / B.normalizer = H/B.normalizer + G/B.normalizer :=
      funext fun _ => add_div _ _ _
    rw [← B.normalized_integral,he]
    exact B.normalized_regular.laws.add (B.normalized_integral.mpr hi) (B.normalized_integral.mpr hj)
  sub hi hj := hi.sub hj
  smul hi c := by
    rw [← B.normalized_integral,smul_div_assoc]
    exact B.normalized_regular.laws.smul (B.normalized_integral.mpr hi) c
  locality hi hj _ ha he := by
    filter_upwards [ae_restrict_of_ae (hi.agree hj),ae_restrict_mem ha] with ω h hω
    exact h (he ω hω)
  dominated := by
    intro H G I hi hg h
    obtain ⟨J,hj⟩ := B.normalized_regular.laws.dominated (B.normalized_integral.mpr hi)
      (hg.div B.normalizer_pred) (by
        filter_upwards [h] with ω hω
        obtain ⟨c,hc⟩ := hω
        refine ⟨c,fun y => ?_⟩
        simp only [Pi.div_apply,abs_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hc y) (abs_nonneg _))
    exact ⟨J,B.normalized_integral.mp hj⟩
  limit := by
    intro H G I J F K hi hj hf hb ht
    refine B.normalized_regular.laws.limit (B.normalized_integral.mpr hi)
      (B.normalized_integral.mpr hj) (fun n => B.normalized_integral.mpr (hf n))
      (fun n z => ?_) fun z => (ht z).div_const _
    simp only [Pi.div_apply,← sub_div,abs_div]
    exact div_le_div_of_nonneg_right (hb n z) (abs_nonneg _)

theorem IsIntegral.add (hi : B.IsIntegral H I) (hj : B.IsIntegral G J) :
    B.IsIntegral (H+G) (I+J) := B.laws.add hi hj

theorem IsIntegral.smul (hi : B.IsIntegral H I) (c : ℝ) :
    B.IsIntegral (c • H) (c • I) := B.laws.smul hi c

theorem IsProcess.add (hx : B.IsProcess H X) (hy : B.IsProcess G Y) :
    B.IsProcess (H+G) (X+Y) := by
  refine ⟨hx.predictable.add hy.predictable,fun t => ?_⟩
  have he : upTo t (H+G) = upTo t H + upTo t G := by
    funext z
    simp only [upTo,indicator,Pi.add_apply]
    split <;> simp
  rw [he]
  exact (hx.value t).add (hy.value t)

theorem IsProcess.cadlag (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) :=
  (B.normalized_process.mpr hx).cadlag B.normalized_regular hr

omit m in
theorem stopAt_div (τ : Ω → WithTop ℝ≥0) (H G : Field d Ω) :
    stopAt τ (H/G) = stopAt τ H / G := by
  funext z
  simp only [stopAt,indicator,Pi.div_apply]
  split <;> simp

theorem full_process_criterion (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    (∃ X, B.IsProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime ξ.F τ → B.IsProcess (stopAt τ H) (stoppedProcess X τ)) ↔
    B.LocallyAdmissible H := by
  simpa only [B.normalized_process,stopAt_div,B.normalized_local hp] using
    SimpleRule.process_criterion B.normalized_regular (hp.div B.normalizer_pred)

theorem IsProcess.stoppedValue (hx : B.IsProcess H X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ξ.F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.IsIntegral (stopAt τ H) (MeasureTheory.stoppedValue X τ) := by
  rw [← B.normalized_integral,← stopAt_div]
  exact (B.normalized_process.mpr hx).stoppedValue B.normalized_regular.continuous
    B.normalized_regular.local_test hτ hf hr

end KernelModel
end LevyIntegration.Noise
