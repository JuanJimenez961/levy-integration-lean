module

public import LevyIntegration.Process.Interval
public import LevyIntegration.LevelPredictable
public import Mathlib.Probability.Process.LocalProperty

@[expose] public section

/-! # Stopping times from space–time mass

An open time window gives the left-continuity needed to test a strict
excess at rational times. No pathwise integrability is required for
the stopping time itself.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {F : ST d × Ω → ℝ≥0∞}

/-- End of the initial interval on which the budget has not been exceeded. -/
def budgetStop (F : ST d × Ω → ℝ≥0∞) (n : ℝ≥0∞) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ s : ℝ≥0, ⨅ (_ : n < past F s ω), (s : WithTop ℝ≥0)

/-- Integer budgets used for a localizing sequence. -/
def budgetTime (F : ST d × Ω → ℝ≥0∞) (n : ℕ) := budgetStop F n

omit m in
theorem past_mono_time (F : ST d × Ω → ℝ≥0∞) (ω : Ω) :
    Monotone (fun t => past F t ω) :=
  fun _ _ h => lintegral_mono_set fun _ hy => lt_of_lt_of_le hy h

omit m in
theorem le_budgetStop (F : ST d × Ω → ℝ≥0∞) (n : ℝ≥0∞) (ω : Ω) (t : ℝ≥0) :
    ↑t ≤ budgetStop F n ω ↔ past F t ω ≤ n := by
  constructor
  · intro h
    by_contra! hbad
    rw [past_eq_iSup,lt_iSup_iff] at hbad
    obtain ⟨q,hq⟩ := hbad
    split at hq
    · next hlt =>
      have hpos : 0 ≤ (q:ℝ) := by
        by_contra! hneg
        simp [past,window_eq,Ioo_eq_empty_of_le hneg.le] at hq
      let s := (q:ℝ).toNNReal
      have he : (s:ℝ) = q := Real.coe_toNNReal _ hpos
      have hle : budgetStop F n ω ≤ s :=
        iInf_le_of_le s (iInf_le _ (show n < past F s ω from he.symm ▸ hq))
      exact hlt.not_ge (he ▸ NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (h.trans hle)))
    · simp at hq
  · intro h
    refine le_iInf fun s => le_iInf fun hs => WithTop.coe_le_coe.mpr ?_
    by_contra! hst
    exact hs.not_ge ((past_mono_time F ω (NNReal.coe_le_coe.mpr hst.le)).trans h)

theorem budgetStop_stopping
    (ha : ∀ t : ℝ≥0, Measurable[ξ.F t] (past F t)) (n : ℝ≥0∞) :
    IsStoppingTime ξ.F (budgetStop F n) := by
  let _ := ξ.rightContinuous
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp_rw [← not_le,le_budgetStop]
  exact (measurableSet_le (ha t) measurable_const).compl

omit m in
theorem le_budgetTime (F : ST d × Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    ↑t ≤ budgetTime F n ω ↔ past F t ω ≤ n :=
  le_budgetStop F n ω t

theorem budgetTime_stopping
    (ha : ∀ t : ℝ≥0, Measurable[ξ.F t] (past F t)) (n : ℕ) :
    IsStoppingTime ξ.F (budgetTime F n) :=
  budgetStop_stopping ha n

theorem budgetTime_localizing
    (ha : ∀ t : ℝ≥0, Measurable[ξ.F t] (past F t))
    (hf : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, past F t ω ≠ ∞) :
    IsLocalizingSequence ξ.F (budgetTime F) P := by
  refine ⟨⟨budgetTime_stopping ha,?_⟩,?_⟩
  · filter_upwards [ae_all_iff.mpr fun k : ℕ => hf k] with ω h
    apply (WithTop.tendsto_nhds_top_iff _).mpr
    intro t
    obtain ⟨k,hk⟩ := exists_nat_gt t
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (h k)
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (WithTop.coe_lt_coe.mpr hk).trans_le
      ((le_budgetTime F j ω k).mpr (hn.le.trans (Nat.cast_le.mpr hj)))
  filter_upwards with ω
  intro i j hij
  refine le_iInf fun s => le_iInf fun hs => iInf_le_of_le s (iInf_le _ ?_)
  exact lt_of_le_of_lt (Nat.cast_le.mpr hij) hs

end LevyIntegration
