module

public import LevyIntegration.Fubini.Truncation

@[expose] public section

/-! # Stochastic Fubini for the Lévy integral with drift and jumps -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {r : ℝ → ℝ}

/-- Absolute integrability of drift is pathwise. The raw jump term uses
L¹ and the compensated term uses an integrable family of L² norms.
These are sufficient conditions for the interchange. -/
structure JumpFubini (ξ : Noise d P) (ρ : Measure α) (H : α → Field d Ω) (r : ℝ → ℝ) :
    Prop where
  truncation : Measurable r
  correction : Integrable (fun z => r z - χ z) ξ.ν
  drift : ∀ a, ∀ᵐ ω ∂P, Integrable (fun y => ξ.changedDrift r * H a (y,ω)) (base d)
  drift_prod : ∀ᵐ ω ∂P, Integrable (fun p : α × ST d => ξ.changedDrift r * H p.1 (p.2,ω))
    (ρ.prod (base d))
  small : ∀ a, MemLp (uncurry (markWith r (H a))) 2 (P.prod ξ.intensity)
  norm : Integrable
    (fun a => (eLpNorm (uncurry (markWith r (H a))) 2 (P.prod ξ.intensity)).toReal) ρ
  large : ∀ a, Integrable (uncurry (markWith (id-r) (H a))) (P.prod ξ.intensity)
  large_prod : Integrable (uncurry fun a => uncurry (markWith (id-r) (H a)))
    (ρ.prod (P.prod ξ.intensity))

variable [SFinite ρ]

theorem drift_fubini (hp : ξ.JointPredictable H) {c : ℝ}
    (hi : ∀ᵐ ω ∂P, Integrable (fun p : α × ST d => c * H p.1 (p.2,ω)) (ρ.prod (base d))) :
    Measurable (fun p : α × Ω => ∫ y, c * H p.1 (y,p.2) ∂base d) ∧
    ∀ᵐ ω ∂P, Integrable (fun a => ∫ y, c * H a (y,ω) ∂base d) ρ ∧
      Integrable (fun y => c * ∫ a, H a (y,ω) ∂ρ) (base d) ∧
      (∫ a, ∫ y, c * H a (y,ω) ∂base d ∂ρ) = ∫ y, c * ∫ a, H a (y,ω) ∂ρ ∂base d := by
  have hm : Measurable (fun q : (α × Ω) × ST d => c * H q.1.1 (q.2,q.1.2)) :=
    measurable_const.mul (hp.measurable.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  filter_upwards [hi] with ω h
  refine ⟨h.integral_prod_left,?_,?_⟩
  · simpa only [integral_const_mul] using h.integral_prod_right
  · simpa only [integral_const_mul] using
      (integral_integral_swap (f := fun a y => c * H a (y,ω)) h)

theorem jump_fubini (hp : ξ.JointPredictable H) (h : ξ.JumpFubini ρ H r) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, ξ.IsIntegral (H a) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      ξ.IsIntegral (fun p => ∫ a, H a p ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  obtain ⟨hD,hd⟩ := drift_fubini hp h.drift_prod
  obtain ⟨X,hX,hx,ix,_,hf,hi⟩ :=
    compensated_fubini (hp.markWith h.truncation) h.small h.norm
  obtain ⟨Y,hY,hy,iy,hl,he⟩ :=
    sample_fubini (hp.markWith (measurable_id.sub h.truncation)) h.large h.large_prod
  let D := fun a ω => ∫ y, ξ.changedDrift r * H a (y,ω) ∂base d
  let I := fun a ω => D a ω + Y a ω + X a ω
  refine ⟨I,(hD.add hY).add hX,fun a => ?_,?_,?_⟩
  · have ha := integral_of_truncation (hp.section_predictable a) h.truncation h.correction
      (h.small a) (h.large a) (h.drift a) (hx a)
    refine ⟨ha.1,ha.2.congr_right ?_⟩
    filter_upwards [hy a] with ω hω
    simp only [I,D,hω]
  · filter_upwards [hd,iy,ix] with ω hω h₁ h₂ using (hω.1.add h₁).add h₂
  · let K : Field d Ω := fun p => ∫ a, H a p ∂ρ
    rw [markWith_integral] at hi
    have hy' : (fun ω => ∫ a, Y a ω ∂ρ) =ᵐ[P]
        fun ω => ∫ z, markWith (id-r) K ω z ∂ξ.N ω := by
      simpa only [markWith,K,integral_mul_const] using he
    have hf' : MemLp (uncurry (markWith r K)) 2 (P.prod ξ.intensity) := by
      unfold K
      rw [← markWith_integral]
      exact hf
    have hl' : Integrable (uncurry (markWith (id-r) K)) (P.prod ξ.intensity) := by
      unfold K
      rw [← markWith_integral]
      exact hl
    have hu := integral_of_truncation hp.integral h.truncation h.correction hf' hl'
      (hd.mono fun _ hω => hω.2.1) hi
    refine ⟨hu.1,hu.2.congr_right ?_⟩
    filter_upwards [hd,iy,ix,hy'] with ω hω h₁ h₂ h₃
    simp only [I,D]
    have hu' : Integrable (fun a => (∫ y, ξ.changedDrift r * H a (y,ω) ∂base d) +
        Y a ω) ρ := hω.1.add h₁
    rw [integral_add hu' h₂,integral_add hω.1 h₁,hω.2.2,h₃]

end LevyIntegration.Noise
