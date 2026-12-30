module

public import LevyIntegration.Future.Gaussian

@[expose] public section

/-! # The centered conditional Fourier character is a bounded continuous martingale -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace GaussianWhite
variable {W : ξ.GaussianWhite} {f : ST d → ℝ} {Y : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

def centeredPhase (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ)
    (u : ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  phase u (X t ω) * (∫ v, phase u (Y v - X t v) ∂P) - ∫ v, phase u (Y v) ∂P

theorem centeredPhase_adapted (ha : Adapted ξ.F X) (Y : Ω → ℝ) (u : ℝ) :
    Adapted ξ.F (centeredPhase P X Y u) := fun t =>
  (((phase_continuous u).measurable.comp (ha t)).mul_const _).sub_const _

theorem norm_phase_mean [IsProbabilityMeasure P] (Y : Ω → ℝ) (u : ℝ) :
    ‖∫ ω, phase u (Y ω) ∂P‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp

theorem centeredPhase_bound [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (Y : Ω → ℝ) (u : ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖centeredPhase P X Y u t ω‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_phase,one_mul]
  exact (add_le_add (norm_phase_mean (fun v => Y v - X t v) u)
    (norm_phase_mean Y u)).trans (by norm_num)

theorem centeredPhase_continuous [IsProbabilityMeasure P] (hy : AEMeasurable Y P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (fun t => X t ω))
    (u : ℝ) (ω : Ω) : Continuous (fun t => centeredPhase P X Y u t ω) := by
  apply Continuous.sub _ continuous_const
  apply Continuous.mul ((phase_continuous u).comp (hc ω))
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun r => ((phase_continuous u).measurable.comp_aemeasurable
      (hy.sub (hm r).aemeasurable)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => (norm_phase ..).le)
    (integrable_const _) (ae_of_all _ fun v => ?_)
  exact ((phase_continuous u).comp (continuous_const.sub (hc v))).tendsto t

theorem centeredPhase_start (hs : X s =ᵐ[P] 0) (Y : Ω → ℝ) (u : ℝ) :
    centeredPhase P X Y u s =ᵐ[P] 0 := by
  have h : (∫ v, phase u (Y v - X s v) ∂P) = ∫ v, phase u (Y v) ∂P := by
    apply integral_congr_ae
    filter_upwards [hs] with v hv
    simp [hv]
  filter_upwards [hs] with ω hω
  simp [centeredPhase,h,hω]

theorem Integral.project_phase (hy : W.Integral (deterministic f) Y) (hf : Measurable f)
    (hx : W.IsProcess (deterministic f) X) (ha : MeasurableSet[ξ.F t] A) (u : ℝ) :
    (∫ ω in A, centeredPhase P X Y u t ω ∂P) =
      (∫ ω in A, phase u (Y ω) ∂P) - P.real A • ∫ ω, phase u (Y ω) ∂P := by
  let _ := ξ.isProbability
  have hi : Integrable (fun ω => phase u (X t ω)) P :=
    (integrable_const (1:ℝ)).mono'
      ((phase_continuous u).measurable.comp hx.adapted.measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_phase ..).le)
  unfold centeredPhase
  rw [integral_sub (hi.integrableOn.mul_const _) (integrable_const _),
    integral_mul_const,integral_const,Measure.real,Measure.restrict_apply_univ,
    ← hy.phase_factor hf hx ha]
  rfl

theorem Integral.phase_void (hy : W.Integral (deterministic f) Y) (hf : Measurable f)
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0) (hA : MeasurableSet[ξ.F s] A)
    (hD : MeasurableSet D) (hF : ξ.intensity D ≠ ∞) (hS : ∀ z ∈ D, (s:ℝ) < markTime z)
    (ht : ∀ z ∈ D, markTime z ≤ (t:ℝ)) (hst : s < t) (u : ℝ) :
    (∫ ω in A ∩ ξ.voidEvent D, phase u (Y ω) ∂P) =
      P.real (A ∩ ξ.voidEvent D) • ∫ ω, phase u (Y ω) ∂P := by
  let _ := ξ.isProbability
  have he : LocallySquareIntegrable (deterministic f) P := fun _ => indicator_energy hy.energy
  have hp := hy.1
  obtain ⟨X,hx,ha,_,hc⟩ := W.exists_continuous hp (fun t =>
    (ae_lt_top (measurable_pathEnergy (hp.upTo t)) (he t)).mono fun _ h => h.ne)
  have h₀ : X s =ᵐ[P] 0 := by
    have hz := hx.integral he s
    have hz' : upTo s (deterministic f) = (0 : Field d Ω) := by
      funext z
      simp only [upTo,indicator,mem_ofPred_eq,deterministic,Pi.zero_apply]
      split
      · next h => exact hs z.1 h.1 h.2
      rfl
    rw [hz'] at hz
    exact hz.unique W.integral_zero
  have hm : MeasurableSet[ξ.F t] (A ∩ ξ.voidEvent D) := by
    rw [← survival_end ξ A ht]
    exact survival_measurable hA hD hst.le
  apply sub_eq_zero.mp
  rw [← hy.project_phase hf hx hm]
  refine VoidLaw.vanish_on_void hA hD hF hS ht hst (centeredPhase_adapted ha Y u)
    (ae_of_all _ (centeredPhase_continuous hy.memLp.aestronglyMeasurable.aemeasurable
      (fun _ => ha.measurable) hc u)) (by norm_num : (0:ℝ) ≤ 2) (centeredPhase_bound X Y u)
      ?_ (centeredPhase_start h₀ Y u)
  intro l r hlr E hE
  rw [hy.project_phase hf hx hE,hy.project_phase hf hx (ξ.F.mono hlr _ hE)]

end GaussianWhite
end LevyIntegration.Noise
