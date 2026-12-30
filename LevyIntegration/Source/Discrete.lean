module

public import LevyIntegration.Source.Augment
public import LevyIntegration.Noise

@[expose] public section

/-! # Convergence of events defined by finitely many counts -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}

theorem prob_event_limit [IsFiniteMeasure P] {A : ℕ → Set Ω} {B : Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ B) :
    Tendsto (fun n => P (A n)) atTop (𝓝 (P B)) := by
  have hh := tendsto_lintegral_of_dominated_convergence (μ := P)
    (F := fun n => (A n).indicator 1) (f := B.indicator 1) (fun _ => 1)
    (fun n => measurable_one.indicator (hA n))
    (fun n => ae_of_all _ fun ω => by simp [indicator]; split <;> simp)
    (by simp) (by
      filter_upwards [h] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      by_cases he : ω ∈ B
      · rw [indicator_of_mem he,indicator_of_mem (hn.mpr he)]
      · rw [indicator_of_notMem he,indicator_of_notMem (mt hn.mp he)])
  rw [lintegral_indicator_one hB] at hh
  exact hh.congr (fun n => lintegral_indicator_one (hA n))

theorem count_eventually {u : ℕ → ℝ≥0∞} {v : ℝ≥0∞} (hu : ∀ n, ∃ k : ℕ, u n = k)
    (hle : ∀ n, u n ≤ v) (ht : Tendsto u atTop (𝓝 v)) (k : ℕ) :
    ∀ᶠ n in atTop, u n = k ↔ v = k := by
  by_cases hk : v = k
  · subst v
    cases k with
    | zero =>
      exact Eventually.of_forall fun n => iff_of_true (le_antisymm (hle n) (by simp)) rfl
    | succ k =>
      filter_upwards [ht.eventually (lt_mem_nhds (show (k : ℝ≥0∞) < (↑(k+1 : ℕ)) by exact_mod_cast Nat.lt_succ_self k))] with n hn
      obtain ⟨r,hr⟩ := hu n
      have hl := hle n
      change (k : ℝ≥0∞) < u n at hn
      rw [hr] at hn hl
      norm_cast at hn hl
      rw [hr,le_antisymm hl (Nat.succ_le_of_lt hn)]
  · filter_upwards [ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hk)] with n hn
    exact iff_of_false hn hk

theorem ae_nat_count [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hm : Measurable X)
    {r : ℝ≥0} (h : ∀ k : ℕ, P {ω | X ω = k} = poissonMeasure r {k}) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, X ω = k := by
  have hd : Pairwise (onFun Disjoint (fun k : ℕ => {ω | X ω = k})) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Nat.cast_injective (R := ℝ≥0∞) (hi.symm.trans hj))
  rw [ae_iff_prob_eq_one]
  · rw [show {ω | ∃ k : ℕ, X ω = k} = ⋃ k : ℕ, {ω | X ω = k} by ext; simp,
      measure_iUnion hd (fun _ => measurableSet_eq_fun hm measurable_const)]
    simp_rw [h]
    simpa using (lintegral_countable' (μ := poissonMeasure r) (fun _ => (1 : ℝ≥0∞))).symm
  · exact Measurable.exists fun _ => hm.eq measurable_const

end LevyIntegration.Source
