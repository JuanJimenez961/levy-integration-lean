module

public import LevyIntegration.Fubini.Sample

@[expose] public section

/-! # Fubini for integrable, uncompensated jumps -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable [SFinite ρ]

/-- Compensation transfers absolute integrability to almost every
sample, simultaneously in the parameter and the mark. -/
theorem JointMarked.integrable_sample (hp : ξ.JointMarked R)
    (hi : Integrable (uncurry fun a => uncurry (R a)) (ρ.prod (P.prod ξ.intensity))) :
    ∀ᵐ ω ∂P, Integrable (uncurry fun a => R a ω) (ρ.prod (ξ.N ω)) := by
  have := ξ.isProbability
  let f := fun (ω : Ω) (z : Mark d) => ∫⁻ a, ‖R a ω z‖ₑ ∂ρ
  have hm : Measurable (uncurry f) := hp.measurable.eNorm.lintegral_prod_left'
  have hpred : ξ.MarkedPredictable f := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    have h := hp.predictable
    unfold MarkedPredictable
    rw [← BorelSpace.measurable_eq (α := Space d), ← BorelSpace.measurable_eq (α := ℝ)] at h ⊢
    exact h.eNorm.lintegral_prod_left'
  have hf : (∫⁻ ω, ∫⁻ z, f ω z ∂ξ.N ω ∂P) ≠ ∞ := by
    rw [ξ.compensation hpred]
    change (∫⁻ ω, ∫⁻ z, uncurry f (ω,z) ∂ξ.intensity ∂P) ≠ ∞
    rw [← lintegral_prod _ hm.aemeasurable]
    have h := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_def,lintegral_prod_symm _ hp.measurable.eNorm.aemeasurable] at h
    exact h.ne
  filter_upwards [ae_lt_top' hpred.aemeasurable hf,ξ.ae_simpleSample] with ω hω hN
  have := hN.sigmaFinite
  have h : Measurable (uncurry fun a => R a ω) := hp.measurable.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  refine ⟨h.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def,lintegral_prod_symm _ h.eNorm.aemeasurable]
  exact hω

/-- A single jointly measurable choice of uncompensated sums realizes
the interchange. Each fixed section is a version of its own sum. -/
theorem sample_fubini (hp : ξ.JointMarked R)
    (hs : ∀ a, Integrable (uncurry (R a)) (P.prod ξ.intensity))
    (hi : Integrable (uncurry fun a => uncurry (R a)) (ρ.prod (P.prod ξ.intensity))) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, I a =ᵐ[P] fun ω => ∫ z, R a ω z ∂ξ.N ω) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      Integrable (fun p : Ω × Mark d => ∫ a, R a p.1 p.2 ∂ρ) (P.prod ξ.intensity) ∧
      (fun ω => ∫ a, I a ω ∂ρ) =ᵐ[P] fun ω => ∫ z, ∫ a, R a ω z ∂ρ ∂ξ.N ω := by
  have := ξ.isProbability
  obtain ⟨I,hI,he⟩ := hp.sample
  have hall : ∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ ∧
      (∫ a, I a ω ∂ρ) = ∫ z, ∫ a, R a ω z ∂ρ ∂ξ.N ω := by
    filter_upwards [hp.integrable_sample hi,ξ.ae_simpleSample,he] with ω hω hN h
    have := hN.sigmaFinite
    have hx : (fun a => I a ω) =ᵐ[ρ] fun a => ∫ z, R a ω z ∂ξ.N ω :=
      hω.prod_right_ae.mono fun a ha => h a ha
    exact ⟨hω.integral_prod_left.congr hx.symm,
      (integral_congr_ae hx).trans (integral_integral_swap hω)⟩
  refine ⟨I,hI,fun a => ?_,hall.mono fun _ h => h.1,hi.integral_prod_right,
    hall.mono fun _ h => h.2⟩
  have ha := hp.section_predictable a
  filter_upwards [he,ha.integrable_sample (ha.first_iff.mp (hs a))] with ω h hω using h a hω

end LevyIntegration.Noise
