module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! # Independence of an infinite remainder from the past -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.IndependentSeries

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {n k : ℕ} {ε : ℝ}

def partialSum (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, X i ω

abbrev generated (X : ℕ → Ω → ℝ) (s : Set ℕ) :=
  ⨆ i ∈ s, MeasurableSpace.comap (X i) inferInstance

theorem generated_le (hm : ∀ i, Measurable (X i)) (s : Set ℕ) : generated X s ≤ m :=
  iSup₂_le fun i _ => (hm i).comap_le

omit m in
theorem measurable_coord {s : Set ℕ} (h : k ∈ s) :
    Measurable[generated X s] (X k) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le k h le_rfl)

omit m in
theorem measurable_before (h : n ≤ k) :
    Measurable[generated X (Iio k)] (partialSum X n) :=
  Finset.measurable_sum _ fun _ hi => measurable_coord (lt_of_lt_of_le (Finset.mem_range.mp hi) h)

omit m in
theorem measurable_after (h : k ≤ n) :
    Measurable[generated X (Ici k)] (fun ω => partialSum X n ω - partialSum X k ω) := by
  simp only [partialSum, ← Finset.sum_Ico_eq_sub _ h]
  exact Finset.measurable_sum _ fun _ hi => measurable_coord (Finset.mem_Ico.mp hi).1

theorem remainder (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (ht : TendstoInMeasure P (partialSum X) atTop Y)
    {A : Set Ω} (ha : MeasurableSet[generated X (Iio k)] A) (ε : ℝ) :
    P (A ∩ {ω | ε ≤ dist (partialSum X k ω) (Y ω)}) =
      P A * P {ω | ε ≤ dist (partialSum X k ω) (Y ω)} := by
  have h : Indep (generated X (Iio k)) (generated X (Ici k)) P :=
    indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi (Iio_disjoint_Ici le_rfl)
  obtain ⟨φ,hφ,hω⟩ := ht.exists_seq_tendsto_ae
  let R := fun ω => liminf (fun j => partialSum X (max k (φ j)) ω - partialSum X k ω) atTop
  have hr : Measurable[generated X (Ici k)] R :=
    Measurable.liminf (fun j => measurable_after (le_max_left k (φ j)))
  have he : {ω | ε ≤ dist (partialSum X k ω) (Y ω)} =ᵐ[P] {ω | ε ≤ |R ω|} := by
    filter_upwards [hω] with ω hh
    have hx : R ω = Y ω - partialSum X k ω := by
      refine Tendsto.liminf_eq ?_
      apply Tendsto.sub_const
      refine hh.congr' ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj
      simp [max_eq_right hj]
    simp [dist_comm (partialSum X k ω),Real.dist_eq,hx]
  rw [measure_congr (EventuallyEqSet.inter (show A =ᵐ[P] A from Eventually.of_forall fun _ => Iff.rfl) he),measure_congr he]
  exact (h.indepSet_of_measurableSet ha (measurableSet_le measurable_const (continuous_abs.measurable.comp hr))).measure_inter_eq_mul

end LevyIntegration.IndependentSeries
