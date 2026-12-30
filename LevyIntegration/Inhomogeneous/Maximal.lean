module

public import LevyIntegration.Inhomogeneous.Tail

@[expose] public section

/-! # An Ottaviani bound for infinite tails -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.IndependentSeries

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {n k : ℕ} {ε : ℝ}

variable [IsFiniteMeasure P]

def errorSet (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (ε : ℝ) (n : ℕ) :=
  {ω | ε ≤ dist (partialSum X n ω) (Y ω)}

def excursions (X : ℕ → Ω → ℝ) (ε : ℝ) (n j : ℕ) :=
  {ω | 2 * ε ≤ dist (partialSum X (n+j) ω) (partialSum X n ω)}

omit m in
theorem first_measurable (X : ℕ → Ω → ℝ) (ε : ℝ) (n j : ℕ) :
    MeasurableSet[generated X (Iio (n+j))] (disjointed (excursions X ε n) j) := by
  let : MeasurableSpace Ω := generated X (Iio (n+j))
  have h i (hij : i ≤ j) :
      MeasurableSet[generated X (Iio (n+j))] (excursions X ε n i) :=
    measurableSet_le measurable_const
      ((measurable_before (Nat.add_le_add_left hij n)).dist (measurable_before (Nat.le_add_right n j)))
  rw [disjointed_eq_inter_compl]
  exact (h j le_rfl).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun hij => (h i hij.le).compl)

theorem first_bound (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (ht : TendstoInMeasure P (partialSum X) atTop Y)
    (he : ∀ k ≥ n, P (errorSet X Y ε k) ≤ 1 / 2) (j : ℕ) :
    P (disjointed (excursions X ε n) j) ≤
      2 * P (disjointed (excursions X ε n) j ∩ errorSet X Y ε n) := by
  let A := disjointed (excursions X ε n) j
  have h : A ⊆ (A ∩ errorSet X Y ε (n+j)) ∪ (A ∩ errorSet X Y ε n) := by
    intro ω hω
    have hh : 2 * ε ≤ dist (partialSum X (n+j) ω) (partialSum X n ω) :=
      disjointed_le (excursions X ε n) j hω
    by_cases hx : ω ∈ errorSet X Y ε (n+j)
    · exact Or.inl ⟨hω,hx⟩
    refine Or.inr ⟨hω,?_⟩
    change ¬ ε ≤ dist _ _ at hx
    change ε ≤ dist _ _
    have hu := dist_triangle_right (partialSum X (n+j) ω) (partialSum X n ω) (Y ω)
    linarith
  have e : P (A ∩ errorSet X Y ε (n+j)) ≤ P A / 2 := by
    rw [show P (A ∩ errorSet X Y ε (n+j)) = P A * P (errorSet X Y ε (n+j)) from
      remainder hm hi ht (first_measurable X ε n j) ε]
    simpa [div_eq_mul_inv] using mul_le_mul_right (he (n+j) (Nat.le_add_right n j)) (P A)
  rw [mul_comm,← ENNReal.div_le_iff (by norm_num) (by norm_num)]
  apply ENNReal.le_of_add_le_add_left (ENNReal.div_ne_top (measure_ne_top P A) (by norm_num : (2:ℝ≥0∞) ≠ 0))
  rw [ENNReal.add_halves]
  exact (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add_left e _))

theorem maximal (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (ht : TendstoInMeasure P (partialSum X) atTop Y)
    (he : ∀ k ≥ n, P (errorSet X Y ε k) ≤ 1 / 2) :
    P (⋃ j, excursions X ε n j) ≤ 2 * P (errorSet X Y ε n) := by
  let D := disjointed (excursions X ε n)
  have hd : Pairwise (onFun Disjoint D) := disjoint_disjointed _
  have hd' (j : ℕ) : MeasurableSet (D j) :=
    generated_le hm _ _ (first_measurable X ε n j)
  have hs (j : ℕ) : AEMeasurable (partialSum X j) P :=
    (Finset.measurable_sum (Finset.range j) fun i _ => hm i).aemeasurable
  have hn : NullMeasurableSet (errorSet X Y ε n) P :=
    nullMeasurableSet_le aemeasurable_const ((hs n).dist (ht.aemeasurable hs))
  rw [← iUnion_disjointed,measure_iUnion hd hd']
  calc
    _ ≤ ∑' j, 2 * P (D j ∩ errorSet X Y ε n) :=
      tsum_le_tsum (first_bound hm hi ht he)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left,← measure_iUnion₀
        (f := fun j => D j ∩ errorSet X Y ε n)
        (fun i j hij => ((hd hij).mono inter_subset_left inter_subset_left).aedisjoint)
        (fun j => (hd' j).nullMeasurableSet.inter hn)]
      exact mul_le_mul_right (measure_mono (iUnion_subset fun _ => inter_subset_right)) _

end LevyIntegration.IndependentSeries
