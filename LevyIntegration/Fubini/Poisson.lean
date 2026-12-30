module

public import LevyIntegration.Fubini.Difference
public import LevyIntegration.Variance.Exact

@[expose] public section

/-! # Stochastic Fubini for general compensated Poisson integrands -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

open GaussianConstruction

private def pairs (ξ : Noise d P) :
    Set (Lp ℝ 2 (P.prod ξ.intensity) × Lp ℝ 2 P) :=
  {z | ∃ F : MarkField d Ω, ξ.RealPredictable F ∧
    uncurry F =ᵐ[P.prod ξ.intensity] z.1 ∧ ξ.CompensatedL2 F z.2}

private theorem norm_eq {z : Lp ℝ 2 (P.prod ξ.intensity) × Lp ℝ 2 P}
    (hz : z ∈ pairs ξ) : ‖z.2‖ = ‖z.1‖ := by
  obtain ⟨F,hp,he,hi⟩ := hz
  have h := hi.energy_eq hp (hp.square_finite ((Lp.memLp z.1).ae_eq he.symm))
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae he.symm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable z.2),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hp.measurable.aestronglyMeasurable,
    ENNReal.toReal_ofNat,lintegral_prod _ (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable,h]
  rfl

private theorem gram (ξ : Noise d P) : Matches (pairs ξ) := by
  intro z hz w hw
  have hd : z-w ∈ pairs ξ := by
    obtain ⟨F,hp,he,hi⟩ := hz
    obtain ⟨G,hq,hg,hj⟩ := hw
    exact ⟨F-G,hp.difference hq,(he.sub hg).trans (Lp.coeFn_sub _ _).symm,
      (hi.sub hj hp hq ((Lp.memLp z.1).ae_eq he.symm)
        ((Lp.memLp w.1).ae_eq hg.symm)).congr_right (Lp.coeFn_sub _ _).symm⟩
  have he : ‖z.2 - w.2‖ = ‖z.1 - w.1‖ := norm_eq hd
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    norm_eq hz,norm_eq hw,he]

/-- A continuous linear realization of the compensated integral on L²
classes, with its characterization on all predictable representatives. -/
theorem compensated_operator (ξ : Noise d P) :
    ∃ V : Lp ℝ 2 (P.prod ξ.intensity) →L[ℝ] Lp ℝ 2 P,
      ∀ {F : MarkField d Ω} {f : Lp ℝ 2 (P.prod ξ.intensity)}, ξ.RealPredictable F →
        uncurry F =ᵐ[P.prod ξ.intensity] f → ξ.CompensatedL2 F (V f) := by
  obtain ⟨V,hV⟩ := Fubini.operator (gram ξ)
  refine ⟨V,?_⟩
  intro F f hp he
  obtain ⟨I,hi⟩ := exists_compensated hp (hp.square_finite ((Lp.memLp f).ae_eq he.symm))
  let g := hi.memLp_two.toLp I
  have hg : ξ.CompensatedL2 F g := hi.congr_right hi.memLp_two.coeFn_toLp.symm
  have hv : V f = g := hV (f,g) ⟨F,hp,he,hg⟩
  exact hv.symm ▸ hg

/-- Stochastic Fubini under an integrable bound on the L² norms of the
marked sections. No first moment of the marks is required. -/
theorem compensated_fubini [SFinite ρ] (hp : ξ.JointMarked R)
    (hm : ∀ a, MemLp (uncurry (R a)) 2 (P.prod ξ.intensity))
    (hi : Integrable (fun a => (eLpNorm (uncurry (R a)) 2 (P.prod ξ.intensity)).toReal) ρ) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, ξ.CompensatedL2 (R a) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      (∀ᵐ z ∂P.prod ξ.intensity, Integrable (fun a => R a z.1 z.2) ρ) ∧
      MemLp (fun z : Ω × Mark d => ∫ a, R a z.1 z.2 ∂ρ) 2 (P.prod ξ.intensity) ∧
      ξ.CompensatedL2 (fun ω z => ∫ a, R a ω z ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  have := ξ.isProbability
  obtain ⟨V,hV⟩ := ξ.compensated_operator
  obtain ⟨I,hI,he,hi',hu,f,hf,hg⟩ := exchange V hp.measurable hm hi
  exact ⟨I,hI,fun a => (hV (hp.section_predictable a) (hm a).coeFn_toLp.symm).congr_right
    (he a).symm,hi',hu,(Lp.memLp f).ae_eq hf.symm,(hV hp.integral hf).congr_right hg.symm⟩

end LevyIntegration.Noise
