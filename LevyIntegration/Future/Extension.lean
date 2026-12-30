module

public import LevyIntegration.Future.Events

@[expose] public section

/-! # Conditional Fourier identities on the future point σ-algebra -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

theorem void_induction {E : Set Ω} (hE : MeasurableSet[ξ.futurePoints s] E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Z : Ω → V} (hi : Integrable Z P)
    (h : ∀ D, ξ.VoidWindow s D → (∫ ω in ξ.voidEvent D, Z ω ∂P) = 0) :
    (∫ ω in E, Z ω ∂P) = 0 := by
  have hu := h ∅ (VoidWindow.empty ξ s)
  rw [voidEvent_empty,setIntegral_univ] at hu
  induction E, hE using MeasurableSpace.induction_on_inter
    (m := ξ.futurePoints s) rfl (voidClass_pi ξ s) with
  | empty => simp
  | basic E he =>
    obtain ⟨D,hd,he⟩ := he
    rw [setIntegral_congr_set he,h D hd]
  | compl E he ih =>
    have hc := integral_add_compl (ξ.futurePoints_le s E he) hi
    rwa [ih,zero_add,hu] at hc
  | iUnion f hd hm ih =>
    rw [integral_iUnion (fun i => ξ.futurePoints_le s _ (hm i)) hd hi.integrableOn]
    simp only [ih,tsum_zero]

theorem past_futurePoints (hA : MeasurableSet[ξ.F s] A)
    {E : Set Ω} (hE : MeasurableSet[ξ.futurePoints s] E) : P (A ∩ E) = P A * P E := by
  let _ := ξ.isProbability
  have hm := ξ.F.le s _ hA
  let Z := fun ω => A.indicator (fun _ => (1:ℝ)) ω - P.real A
  have hi : Integrable Z P := ((integrable_const _).indicator hm).sub (integrable_const _)
  have he (F : Set Ω) : (∫ ω in F, Z ω ∂P) = P.real (A ∩ F) - P.real A * P.real F := by
    unfold Z
    rw [integral_sub (((integrable_const (1:ℝ)).indicator hm).integrableOn)
      (integrable_const _),integral_indicator hm,Measure.restrict_restrict hm,
      integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,
      measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,mul_comm (P.real F)]
  have hz : (∫ ω in E, Z ω ∂P) = 0 := by
    apply void_induction hE hi
    rintro D ⟨hd,hf,hs,_⟩
    have he' := ξ.count_law s hA hd hs hf 0
    have hp := ξ.count_law s MeasurableSet.univ hd hs hf 0
    rw [Nat.cast_zero] at he' hp
    rw [univ_inter,measure_univ,one_mul] at hp
    have hk : P (A ∩ ξ.voidEvent D) = P A * P (ξ.voidEvent D) := by
      rw [← hp] at he'
      exact he'
    rw [he,measureReal_def,hk,ENNReal.toReal_mul,measureReal_def,measureReal_def,sub_self]
  rw [he,measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul] at hz
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp (sub_eq_zero.mp hz)

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {f : ST d → ℝ} {Y : Ω → ℝ}

theorem Integral.phase_future (hy : W.Integral (deterministic f) Y) (hf : Measurable f)
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0) (hA : MeasurableSet[ξ.F s] A)
    {E : Set Ω} (hE : MeasurableSet[ξ.futurePoints s] E) (u : ℝ) :
    (∫ ω in A ∩ E, phase u (Y ω) ∂P) = P.real (A ∩ E) • ∫ ω, phase u (Y ω) ∂P := by
  let _ := ξ.isProbability
  have hm := ξ.F.le s _ hA
  let c := ∫ ω, phase u (Y ω) ∂P
  let Z := A.indicator fun ω => phase u (Y ω) - c
  have hi : Integrable (fun ω => phase u (Y ω)) P := (integrable_const (1:ℝ)).mono'
    ((phase_continuous u).measurable.comp_aemeasurable
      hy.memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_phase ..).le)
  have he (F : Set Ω) : (∫ ω in F, Z ω ∂P) =
      (∫ ω in A ∩ F, phase u (Y ω) ∂P) - P.real (A ∩ F) • c := by
    unfold Z
    rw [integral_indicator hm,Measure.restrict_restrict hm,
      integral_sub hi.integrableOn (integrable_const _),integral_const,
      measureReal_restrict_apply_univ]
  apply sub_eq_zero.mp
  rw [← he]
  refine void_induction hE ((hi.sub (integrable_const c)).indicator hm) ?_
  rintro D ⟨hd,hf',hs',t,ht,hb⟩
  rw [he,hy.phase_void hf hs hA hd hf' hs' hb ht,sub_self]

end GaussianWhite
end LevyIntegration.Noise
