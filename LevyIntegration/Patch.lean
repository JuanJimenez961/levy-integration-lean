module

public import LevyIntegration.LocalMoment

@[expose] public section

/-!
# Limits in probability on a countable cover

On overlaps the limits agree almost surely. A finite union of covering
events leaves an exceptional set of arbitrarily small probability.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace LevyIntegration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ℕ → Ω → ℝ}
  {I : Ω → ℝ}

private theorem limit_on_subset {A B : Set Ω} (h : A ⊆ B)
    (hl : TendstoInMeasure (P.restrict B) F atTop I) :
    TendstoInMeasure (P.restrict A) F atTop I := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl ε hε)
    (fun _ => zero_le) (fun _ => Measure.restrict_mono_set P h _)

private theorem limit_on_union {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hA : TendstoInMeasure (P.restrict A) F atTop I)
    (hB : TendstoInMeasure (P.restrict B) F atTop I) :
    TendstoInMeasure (P.restrict (A ∪ B)) F atTop I := by
  intro ε hε
  have h := (hA ε hε).add (hB ε hε)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun _ => ?_)
  rw [Measure.restrict_apply' (ha.union hb), Measure.restrict_apply' ha,
    Measure.restrict_apply' hb, inter_union_distrib_left]
  exact measure_union_le _ _

variable [IsProbabilityMeasure P] {E : ℕ → Set Ω}

/-- The same limit on each event gives convergence under P. The sequence
and the limit need not be measurable for this implication. -/
theorem patch_limit_given (he : ∀ n, MeasurableSet (E n)) (hc : ∀ᵐ ω ∂P, ∃ n, ω ∈ E n)
    (hl : ∀ n, TendstoInMeasure (P.restrict (E n)) F atTop I) :
    TendstoInMeasure P F atTop I := by
  let U := fun n : ℕ => ⋃ k < n, E k
  have hm (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => he k
  have hu (n : ℕ) : TendstoInMeasure (P.restrict (U n)) F atTop I := by
    induction n with
    | zero =>
      intro ε _
      simp [U]
    | succ n ih =>
      unfold U
      rw [biUnion_lt_succ]
      exact limit_on_union (hm n) (he n) ih (hl n)
  have ha : Antitone (fun n => (U n)ᶜ) := by
    intro i j hij ω hω h
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp h
    exact hω (mem_iUnion₂.mpr ⟨k,hk.trans_le hij,hk'⟩)
  have hz : P (⋂ n, (U n)ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hc)
    rintro ω hω ⟨n,hn⟩
    exact (mem_iInter.mp hω (n+1)) (mem_iUnion₂.mpr ⟨n,lt_add_one n,hn⟩)
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hm n).compl.nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hδ).exists
  have h := (hu n ε hε).const_add (P (U n)ᶜ)
  rw [add_zero] at h
  filter_upwards [h.eventually_lt_const hn] with j hj
  rw [Measure.restrict_apply' (hm n)] at hj
  refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) hj.le
  intro ω hω
  by_cases hU : ω ∈ U n
  · exact Or.inr ⟨hω,hU⟩
  · exact Or.inl hU

/-- Local limits are unique on every overlap. Select any one covering
event at each point and use its limit. -/
theorem patch_limit (he : ∀ n, MeasurableSet (E n)) (hc : ∀ᵐ ω ∂P, ∃ n, ω ∈ E n)
    (hf : ∀ n, AEMeasurable (F n) P)
    (hl : ∀ n, ∃ I : Ω → ℝ, TendstoInMeasure (P.restrict (E n)) F atTop I) :
    ∃ J : Ω → ℝ, AEMeasurable J P ∧ TendstoInMeasure P F atTop J := by
  classical
  choose I hI using hl
  let J := fun ω => if h : ∃ n, ω ∈ E n then I h.choose ω else 0
  have heq (n m : ℕ) : ∀ᵐ ω ∂P, ω ∈ E n ∩ E m → I n ω = I m ω := by
    rw [← ae_restrict_iff' ((he n).inter (he m))]
    exact tendstoInMeasure_ae_unique (limit_on_subset inter_subset_left (hI n))
      (limit_on_subset inter_subset_right (hI m))
  have hagree (n : ℕ) : I n =ᵐ[P.restrict (E n)] J := by
    apply (ae_restrict_iff' (he n)).mpr
    filter_upwards [ae_all_iff.mpr (heq n)] with ω hω
    intro hn
    have h : ∃ m, ω ∈ E m := ⟨n,hn⟩
    unfold J
    rw [dite_eq_left h]
    exact hω h.choose ⟨hn,h.choose_spec⟩
  have ht := patch_limit_given he hc (fun n => (hI n).congr_right (hagree n))
  exact ⟨J,ht.aemeasurable hf,ht⟩

end LevyIntegration
