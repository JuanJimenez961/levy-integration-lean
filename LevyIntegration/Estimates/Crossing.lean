module

public import LevyIntegration.Estimates.Supremum
public import Mathlib.Probability.Process.Stopping

@[expose] public section

/-! # Threshold crossings on arbitrary finite observation sets -/

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.MaximalInequality

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} {S : Finset ℝ≥0} {s t : ℝ≥0} {p : ℝ}

theorem first_hit_finite (ha : Adapted ℱ X) (hs : ∀ r ∈ S, r ≤ t) (p : ℝ) (c : ℝ≥0∞) :
    ∃ τ, IsStoppingTime ℱ τ ∧ (range τ).Finite ∧ (∀ u : ℝ≥0, u ≤ t → (∀ r ∈ S, u ≤ r) → ∀ ω, ↑u ≤ τ ω) ∧
      ∀ ω, (∃ r ∈ S, c ≤ ‖X r ω‖ₑ ^ p) → c ≤ ‖stoppedProcess X τ t ω‖ₑ ^ p := by
  classical
  induction S using Finset.induction_on_min with
  | empty =>
    exact ⟨_,isStoppingTime_const ℱ t,finite_range_const,
      fun _ h _ _ => WithTop.coe_le_coe.mpr h,by simp⟩
  | insert s S hs' ih =>
    have hst := hs s (Finset.mem_insert_self _ _)
    obtain ⟨τ,hτ,hf,hl,hh⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    let E := {ω | c ≤ ‖X s ω‖ₑ ^ p}
    have hm : MeasurableSet[ℱ s] E := by
      let : MeasurableSpace Ω := ℱ s
      exact measurableSet_le measurable_const ((ha s).eNorm.pow_const _)
    have hσ := (isStoppingTime_const ℱ s).piecewise_of_le hτ (fun _ => le_rfl)
      (hl s hst fun r hr => (hs' r hr).le) hm
    refine ⟨_,hσ,?_,?_,?_⟩
    · refine (hf.insert (↑s : WithTop ℝ≥0)).subset ?_
      rintro _ ⟨ω,rfl⟩
      by_cases hω : ω ∈ E
      · rw [piecewise_eq_of_mem _ _ _ hω]
        exact mem_insert _ _
      · rw [piecewise_eq_of_notMem _ _ _ hω]
        exact mem_insert_of_mem _ (mem_range_self ω)
    · intro u hu hb ω
      by_cases he : ω ∈ E
      · rw [piecewise_eq_of_mem _ _ _ he]
        exact WithTop.coe_le_coe.mpr (hb s (Finset.mem_insert_self _ _))
      rw [piecewise_eq_of_notMem _ _ _ he]
      exact hl u hu (fun r hr => hb r (Finset.mem_insert_of_mem hr)) ω
    rintro ω ⟨r,hr,he⟩
    by_cases hw : ω ∈ E
    · simp only [stoppedProcess,piecewise_eq_of_mem _ _ _ hw,
        min_eq_right (WithTop.coe_le_coe.mpr hst),show (↑s : WithTop ℝ≥0).untopA = s from rfl]
      exact hw
    have hr' : r ∈ S := (Finset.mem_insert.mp hr).resolve_left (fun e => hw (show c ≤ ‖X s ω‖ₑ ^ p from e ▸ he))
    simpa only [stoppedProcess,piecewise_eq_of_notMem _ _ _ hw] using hh ω ⟨r,hr',he⟩

theorem peak_stop (ha : Adapted ℱ X) (hs : ∀ r ∈ S, r ≤ t)
    (hne : S.Nonempty) (p : ℝ) (c : ℝ≥0∞) :
    ∃ τ, IsStoppingTime ℱ τ ∧ ∀ ω, c ≤ ENNReal.ofReal (peak X S ω) ^ p →
      c ≤ ‖stoppedProcess X τ t ω‖ₑ ^ p := by
  obtain ⟨τ,hτ,_,_,hh⟩ := first_hit_finite ha hs p c
  refine ⟨τ,hτ,fun ω he => hh ω ?_⟩
  obtain ⟨r,hr,he'⟩ := S.exists_mem_eq_sup hne (fun u => ‖X u ω‖₊)
  exact ⟨r,hr,by simpa only [peak,he',coe_nnNorm,ofReal_norm] using he⟩

end LevyIntegration.MaximalInequality
