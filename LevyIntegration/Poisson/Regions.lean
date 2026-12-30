module

public import LevyIntegration.Poisson.Counts

@[expose] public section

/-! # Information carried by the restriction to a measurable region -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

variable {ι : Type*} [Fintype ι] {F : ι → E → ℝ} {X : ι → Measure E → ℝ}
    {C : ι → Set E}

variable {A D : Set E} {κ : Type*} [Fintype κ] {G' : κ → Set E}

theorem Spec.recover (h : Spec μ P) (hm : ∀ i, MeasurableSet (C i)) (hf : ∀ i, μ (C i) ≠ ∞) :
    (fun M i => ENNReal.ofReal (M.real (C i))) =ᵐ[P] (fun M i => M (C i)) := by
  filter_upwards [ae_all_iff.mpr fun i => h.finite (hm i) (hf i)] with M hM
  exact funext fun i => ENNReal.ofReal_toReal (hM i)

theorem Spec.separated (h : Spec μ P) (hm : ∀ i, MeasurableSet (C i)) (hf : ∀ i, μ (C i) ≠ ∞)
    (hm' : ∀ j, MeasurableSet (G' j)) (hf' : ∀ j, μ (G' j) ≠ ∞)
    (hd : ∀ i j, Disjoint (C i) (G' j)) :
    IndepFun (fun M : Measure E => fun i => M (C i))
      (fun M : Measure E => fun j => M (G' j)) P := by
  have h₁ := Test.vector (fun i => h.count_test (hm i) (hf i))
  have h₂ := Test.vector (fun j => h.count_test (hm' j) (hf' j))
  have hel : Measurable (fun x : ι → ℝ => fun i => ENNReal.ofReal (x i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).ennreal_ofReal
  have her : Measurable (fun x : κ → ℝ => fun j => ENNReal.ofReal (x j)) :=
    Measurable.of_eval fun j => (measurable_pi_apply j).ennreal_ofReal
  refine ((h₁.indep h₂ h ?_).comp hel her).congr (h.recover hm hf) (h.recover hm' hf')
  intro x
  by_cases hx : ∃ i, x ∈ C i
  · obtain ⟨i,hi⟩ := hx
    exact Or.inr <| funext fun j => indicator_of_notMem (disjoint_left.mp (hd i j) hi) _
  · exact Or.inl <| funext fun i => indicator_of_notMem (fun hi => hx ⟨i,hi⟩) _

def Windows (μ : Measure E) (A : Set E) :=
  {B : Set E // MeasurableSet B ∧ μ B ≠ ∞ ∧ B ⊆ A}

@[instance_reducible] def observed (s : Finset (Windows μ A)) : MeasurableSpace (Measure E) :=
  MeasurableSpace.comap (fun M : Measure E => fun i : s => M i.val.val) inferInstance

@[instance_reducible] def region (μ : Measure E) (A : Set E) : MeasurableSpace (Measure E) :=
  ⨆ s : Finset (Windows μ A), observed s

theorem observed_eval (s : Finset (Windows μ A)) (i : s) :
    Measurable[observed s] (fun M : Measure E => M i.val.val) :=
  (measurable_pi_apply i).comp (measurable_iff_comap_le.mpr (le_refl (observed s)))

theorem observed_mono : Monotone (observed (μ := μ) (A := A)) := by
  intro s t hst
  apply Measurable.comap_le
  let _ := observed t
  exact Measurable.of_eval fun i => observed_eval t ⟨i.val,hst i.property⟩

theorem observed_le (s : Finset (Windows μ A)) : observed s ≤ (inferInstance : MeasurableSpace (Measure E)) :=
  (Measurable.of_eval (fun i : s => Measure.measurable_coe i.val.property.1)).comap_le

theorem region_le (μ : Measure E) (A : Set E) : region μ A ≤ (inferInstance : MeasurableSpace (Measure E)) :=
  iSup_le observed_le

theorem finite_observable (hb : MeasurableSet B) (hf : μ B ≠ ∞) (hs : B ⊆ A) :
    Measurable[region μ A] (fun M : Measure E => M B) := by
  let b : Windows μ A := ⟨B,hb,hf,hs⟩
  exact (observed_eval {b} ⟨b,Finset.mem_singleton_self _⟩).mono (le_iSup observed {b}) le_rfl

theorem region_mono (μ : Measure E) (h : A ⊆ D) : region μ A ≤ region μ D := by
  refine iSup_le fun s => Measurable.comap_le ?_
  let _ := region μ D
  exact Measurable.of_eval fun i : s => finite_observable i.val.property.1
    i.val.property.2.1 (i.val.property.2.2.trans h)

theorem observable [SigmaFinite μ] (hb : MeasurableSet B) (hs : B ⊆ A) :
    Measurable[region μ A] (fun M : Measure E => M B) := by
  let S := fun n => B ∩ spanningSets μ n
  have hm : Monotone S := fun _ _ h => inter_subset_inter_right B (monotone_spanningSets μ h)
  have hu : (⋃ n, S n) = B := by simp [S,← inter_iUnion]
  have he (M : Measure E) : M B = ⨆ n, M (S n) := by rw [← hm.measure_iUnion,hu]
  simp_rw [he]
  exact Measurable.iSup fun n => finite_observable (hb.inter (measurableSet_spanningSets μ n))
    (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_right))
    (inter_subset_left.trans hs)

theorem Spec.indep_regions (h : Spec μ P) (hd : Disjoint A D) :
    Indep (region μ A) (region μ D) P := by
  classical
  have := h.probability
  refine indep_iSup_of_monotone (fun s => Indep.symm ?_) observed_le (region_le _ _) observed_mono
  refine indep_iSup_of_monotone (fun t => ?_) observed_le (observed_le s) observed_mono
  exact h.separated (fun j : t => j.val.property.1) (fun j => j.val.property.2.1)
    (fun i : s => i.val.property.1) (fun i => i.val.property.2.1)
    (fun j i => hd.symm.mono j.val.property.2.2 i.val.property.2.2)

theorem Spec.conditional (h : Spec μ P) (hd : Disjoint A D)
    {U : Set (Measure E)} (hu : MeasurableSet[region μ A] U)
    (hm : ∀ i, MeasurableSet (C i)) (hc : Pairwise fun i j => Disjoint (C i) (C j))
    (hs : ∀ i, C i ⊆ D) (hf : ∀ i, μ (C i) ≠ ∞) (k : ι → ℕ) :
    P (U ∩ {M | ∀ i, M (C i) = (k i:ℝ≥0∞)}) =
      P U * ∏ i, poissonMeasure (μ (C i)).toNNReal {k i} := by
  rw [← h.counts hm hc hf k]
  refine (Indep_iff _ _ _).mp (h.indep_regions hd) _ _ hu ?_
  rw [ofPred_forall]
  let _ := region μ D
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    (finite_observable (hm i) (hf i) (hs i)) measurable_const

end LevyIntegration.Source.Poisson
