module

public import LevyIntegration.Calculus.Laws
import all LevyIntegration.DominatedMean

@[expose] public section

/-! # Predictable multiples of increments with unbounded coefficients -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}
variable {s t : ℝ≥0} {K : Ω → ℝ}

/-- A coefficient known at time s on the open-left interval (s,t]. -/
def intervalWeight (d : ℕ) (s t : ℝ≥0) (K : Ω → ℝ) : Field d Ω :=
  fun z => (Ioc (s:ℝ) t).indicator (fun _ => K z.2) z.1.1

theorem intervalWeight_predictable (hk : Measurable[ξ.F s] K) (t : ℝ≥0) :
    ξ.Predictable (intervalWeight d s t K) := by
  have h : Measurable K := hk.mono (ξ.F.le _) le_rfl
  constructor
  · exact (h.comp measurable_snd).indicator (measurable_fst.fst measurableSet_Ioc)
  intro A hA
  let p := fun z : (ℝ≥0 × Ω) × Space d => intervalWeight d s t K (((z.1.1:ℝ),z.2),z.1.2)
  change MeasurableSet[ξ.F.predictable.prod (borel (Space d))] (p ⁻¹' A)
  let E : Set ((ℝ≥0 × Ω) × Space d) := Prod.fst ⁻¹' (Ioc s t ×ˢ (K ⁻¹' A))
  have hE : MeasurableSet[ξ.F.predictable.prod (borel (Space d))] E :=
    (measurableSet_predictable_Ioc_prod s t (hk hA)).preimage measurable_fst
  by_cases ha : 0 ∈ A
  · have he : p ⁻¹' A = E ∪ (Prod.fst ⁻¹' (Ioc s t ×ˢ (univ : Set Ω)))ᶜ := by
      ext z
      by_cases hz : s < z.1.1 ∧ z.1.1 ≤ t <;>
        simp [p,E,intervalWeight,indicator,mem_Ioc,hz,ha]
    rw [he]
    exact hE.union ((measurableSet_predictable_Ioc_prod (𝓕 := ξ.F) s t MeasurableSet.univ).preimage
      measurable_fst).compl
  · have he : p ⁻¹' A = E := by
      ext z
      by_cases hz : s < z.1.1 ∧ z.1.1 ≤ t <;>
        simp [p,E,intervalWeight,indicator,mem_Ioc,hz,ha]
    rw [he]
    exact hE

omit m in
theorem intervalWeight_mul (hst : s ≤ t) (K : Ω → ℝ) (H : Field d Ω) (z : ST d × Ω) :
    (intervalWeight d s t K * H) z = K z.2 * (upTo t H - upTo s H) z := by
  have hs := s.coe_nonneg
  have ht : (s:ℝ) ≤ t := hst
  simp only [Pi.mul_apply,intervalWeight,Pi.sub_apply,upTo,indicator,mem_Ioc,mem_ofPred_eq]
  split_ifs <;> first | ring1 | grind

namespace IntegralLaws

private theorem exists_weight (L : ξ.IntegralLaws R) (hx : ∀ t, R (upTo t H) (X t))
    (hst : s ≤ t) (hk : Measurable[ξ.F s] K) :
    ∃ J, R (intervalWeight d s t K * H) J := by
  have hp : ξ.Predictable (intervalWeight d s t K * H) := by
    have he : intervalWeight d s t K * H = intervalWeight d s t K * upTo t H := by
      funext z
      simp only [Pi.mul_apply,intervalWeight,upTo,indicator,mem_Ioc,mem_ofPred_eq]
      have hs := s.coe_nonneg
      split_ifs <;> first | ring1 | grind
    rw [he]
    exact (intervalWeight_predictable hk t).mul (L.predictable (hx t))
  refine L.dominated (L.sub (hx t) (hx s)) hp (ae_of_all _ fun ω => ⟨|K ω|,fun y => ?_⟩)
  rw [intervalWeight_mul hst,abs_mul]

private theorem weight_countable (L : ξ.IntegralLaws R) (hx : ∀ t, R (upTo t H) (X t))
    (hst : s ≤ t) (hk : Measurable[ξ.F s] K) (hc : (range K).Countable) :
    R (intervalWeight d s t K * H) (K * (X t - X s)) := by
  obtain ⟨J,hj⟩ := L.exists_weight hx hst hk
  apply L.congr hj
  have he (c : ℝ) : ∀ᵐ ω ∂P, K ω = c → J ω = c * (X t - X s) ω := by
    have hm : MeasurableSet (K ⁻¹' {c}) := ξ.F.le s _ (hk (measurableSet_singleton _))
    apply (ae_restrict_iff' hm).mp
    refine L.locality hj (L.smul (L.sub (hx t) (hx s)) c) hm ?_
    intro ω hω y
    rw [intervalWeight_mul hst]
    exact congrArg (· * _) (show K ω = c from hω)
  filter_upwards [(ae_ball_iff hc).mpr fun c _ => he c] with ω hω
  exact hω (K ω) (mem_range_self ω) rfl

/-- The coefficient is real-valued and measurable at the left endpoint.
There is no deterministic upper bound or moment assumption on it. -/
theorem increment (L : ξ.IntegralLaws R) (hx : ∀ t, R (upTo t H) (X t))
    (hst : s ≤ t) (hk : Measurable[ξ.F s] K) :
    R (intervalWeight d s t K * H) (K * (X t - X s)) := by
  let _ := ξ.isProbability
  let U (n : ℕ) := inward n ∘ K
  have hu (n) : R (intervalWeight d s t (U n) * H) (U n * (X t - X s)) := by
    have hm : Measurable (inward n) :=
      (lower n).measurable.sub ((lower n).measurable.comp measurable_neg)
    apply L.weight_countable hx hst (hm.comp hk)
    have hf := (lower n).finite_range
    refine (Set.Finite.image2 (· - ·) hf hf).countable.mono ?_
    rintro _ ⟨ω,rfl⟩
    exact ⟨_,mem_range_self (K ω),_,mem_range_self (-K ω),rfl⟩
  obtain ⟨J,hj⟩ := L.exists_weight hx hst hk
  have h1 := L.limit hj hj hu (fun n z => by
    simp only [intervalWeight_mul hst,U,comp_apply,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (inward_bounds _ _).2 (abs_nonneg _)) (fun z => by
      simp only [intervalWeight_mul hst,U,comp_apply]
      exact (inward_tendsto _).mul_const _)
  refine L.congr hj (tendstoInMeasure_ae_unique h1 ?_)
  apply tendstoInMeasure_of_tendsto_ae (fun n => (L.measurable (hu n)).aestronglyMeasurable)
  exact ae_of_all _ fun ω => (inward_tendsto (K ω)).mul_const ((X t - X s) ω)

end IntegralLaws
end LevyIntegration.Noise
