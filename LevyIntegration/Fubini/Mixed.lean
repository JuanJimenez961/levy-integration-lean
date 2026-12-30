module

public import LevyIntegration.Fubini.Jump
public import LevyIntegration.Fubini.Gaussian
public import LevyIntegration.Mixed.Integral

@[expose] public section

/-! # Stochastic Fubini for the mixed Daniell integral -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

namespace MixedBasis

variable {B : ξ.MixedBasis} {r : ℝ → ℝ}

/-- Sufficient hypotheses for mixed Fubini. The Gaussian bound concerns
only the scaled field and so imposes no condition when the scale is zero. -/
structure FubiniConditions (B : ξ.MixedBasis) (ρ : Measure α) (H : α → Field d Ω)
    (r : ℝ → ℝ) : Prop where
  jump : ξ.JumpFubini ρ H r
  gaussian : ∀ a, MemLp (B.σ • H a) 2 ((base d).prod P)
  norm : Integrable (fun a => (eLpNorm (B.σ • H a) 2 ((base d).prod P)).toReal) ρ

theorem fubiniConditions_of_zero (hz : B.σ = 0) (h : ξ.JumpFubini ρ H r) :
    B.FubiniConditions ρ H r := by
  refine ⟨h,fun a => ?_,?_⟩ <;> simp [hz]

/-- Jointly measurable sections of the full mixed extension, with
almost surely absolutely convergent parameter integral. -/
theorem fubini [SFinite ρ] (hp : ξ.JointPredictable H) (h : B.FubiniConditions ρ H r) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, B.IsIntegral (H a) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      B.IsIntegral (fun p => ∫ a, H a p ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  obtain ⟨J,hJ,hj,ij,ej⟩ := jump_fubini hp h.jump
  obtain ⟨G,hG,hg,ig,_,eg⟩ := B.white.fubini (hp.smul B.σ) h.gaussian h.norm
  refine ⟨fun a => J a + G a,hJ.add hG,fun a =>
    of_components (hp.section_predictable a) (hj a) (hg a).localIntegral,?_,?_⟩
  · filter_upwards [ij,ig] with ω h₁ h₂ using h₁.add h₂
  · have he : (fun p => ∫ a, (B.σ • H a) p ∂ρ) = B.σ • (fun p => ∫ a, H a p ∂ρ) := by
      funext p
      simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
    rw [he] at eg
    apply (of_components hp.integral ej eg.localIntegral).congr
    filter_upwards [ij,ig] with ω h₁ h₂ using (integral_add h₁ h₂).symm

end MixedBasis

end LevyIntegration.Noise
