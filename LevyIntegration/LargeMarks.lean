module

public import LevyIntegration.Integral
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-!
# Bounded transformed jumps on each sample

On a finite-intensity window, simultaneous integer counts on a countable
basis imply the absence of sets of strictly positive mass below one.
Outer regularity extends this fact to all sets at once, so the set may
depend on the realization. Markov's inequality then gives the required
bound from the integrability of the first cutoff sum.
-/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal

namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A single future set of finite intensity has a finite integer count. -/
theorem ae_nat_count (ξ : Noise d P) {B : Set (ST d × ℝ)}
    (hB : MeasurableSet B) (hpos : ∀ a ∈ B, 0 < a.1.1)
    (hfin : ξ.intensity B ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, ξ.N ω B = (k : ℝ≥0∞) := by
  let _ := ξ.isProbability
  let D := fun k : ℕ => {ω | ξ.N ω B = (k : ℝ≥0∞)}
  have hp : ∀ k, P (D k) = poissonMeasure (ξ.intensity B).toNNReal {k} := by
    intro k
    simpa only [univ_inter, measure_univ, one_mul] using
      ξ.count_law 0 MeasurableSet.univ hB hpos hfin k
  have hm : ∀ k, MeasurableSet (D k) := fun _ => measurableSet_eq_fun
    ((Measure.measurable_coe hB).comp ξ.measurable) measurable_const
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hne
    apply disjoint_left.mpr
    intro ω hi hj
    exact hne (Nat.cast_injective (R := ℝ≥0∞) (hi.symm.trans hj))
  have hmass : P (⋃ k, D k) = 1 := by
    rw [measure_iUnion hd hm]
    simp_rw [hp]
    simpa using (lintegral_countable' (μ := poissonMeasure (ξ.intensity B).toNNReal)
      (fun _ => (1 : ℝ≥0∞))).symm
  have hu := (ae_iff_prob_eq_one (MeasurableSet.iUnion hm).mem).mpr hmass
  filter_upwards [hu] with ω hω
  exact mem_iUnion.mp hω

private theorem null_of_lt_one_on_basis {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [SecondCountableTopology X] {μ : Measure X} [μ.OuterRegular]
    (h : ∀ s : countableBasis X, ∃ k : ℕ, μ s = (k : ℝ≥0∞)) :
    ∀ A : Set X, μ A < 1 → μ A = 0 := by
  intro A hA
  obtain ⟨U, hAU, hU, hμU⟩ := A.exists_isOpen_lt_of_lt 1 hA
  let I := {s : countableBasis X // (s : Set X) ⊆ U}
  have hcover : A ⊆ ⋃ s : I, (s.val : Set X) := by
    intro x hx
    obtain ⟨s, hs, hxs, hsU⟩ :=
      (isBasis_countableBasis X).exists_subset_of_mem_open (hAU hx) hU
    exact mem_iUnion.mpr ⟨⟨⟨s,hs⟩, hsU⟩, hxs⟩
  refine measure_mono_null hcover (measure_iUnion_null fun s => ?_)
  have hlt := (measure_mono s.property).trans_lt hμU
  obtain ⟨k, hk⟩ := h s.val
  rw [hk] at hlt ⊢
  have hk' : k < 1 := by exact_mod_cast hlt
  simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk')]

/-- Counts below one vanish simultaneously for every set in a fixed window. -/
theorem ae_window_null_of_lt_one (ξ : Noise d P) {W : Set (ST d × ℝ)}
    (hW : MeasurableSet W) (hpos : ∀ a ∈ W, 0 < a.1.1)
    (hfin : ξ.intensity W ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ A : Set (ST d × ℝ), ξ.N ω A < 1 → ξ.N ω (A ∩ W) = 0 := by
  have hB := ae_all_iff.mpr (fun s : countableBasis (ST d × ℝ) =>
    ξ.ae_nat_count ((isOpen_of_mem_countableBasis s.property).measurableSet.inter hW)
      (fun a ha => hpos a ha.2) (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)))
  filter_upwards [ξ.ae_nat_count hW hpos hfin, hB] with ω hw hb
  obtain ⟨k,hk⟩ := hw
  have : IsFiniteMeasure ((ξ.N ω).restrict W) := isFiniteMeasure_restrict.mpr
    (by rw [hk]; exact ENNReal.natCast_ne_top k)
  have hm : ∀ s : countableBasis (ST d × ℝ),
      ∃ k : ℕ, (ξ.N ω).restrict W s = (k : ℝ≥0∞) := by
    intro s
    rw [Measure.restrict_apply' hW]
    exact hb s
  intro A hA
  rw [← Measure.restrict_apply' hW]
  exact null_of_lt_one_on_basis hm A ((Measure.restrict_apply_le W A).trans_lt hA)

/-- A probability-one event on which every set with count below one is null.
In particular the set may be selected after the realization is fixed. -/
theorem ae_null_of_lt_one (ξ : Noise d P) :
    ∀ᵐ ω ∂P, ∀ A : Set (ST d × ℝ), ξ.N ω A < 1 → ξ.N ω A = 0 := by
  let W := fun n : ℕ => spanningSets ξ.intensity n ∩ {a | 0 < a.1.1}
  have hm : ∀ n, MeasurableSet (W n) := fun n =>
    (measurableSet_spanningSets ξ.intensity n).inter (measurableSet_lt measurable_const
      (measurable_fst.comp measurable_fst))
  have hfin : ∀ n, ξ.intensity (W n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (measure_spanningSets_lt_top ξ.intensity n).ne
      (measure_mono inter_subset_left)
  have h := ae_all_iff.mpr fun n => ξ.ae_window_null_of_lt_one (hm n)
    (fun _ ha => ha.2) (hfin n)
  filter_upwards [ξ.positiveTimes, h] with ω htime hω
  intro A hA
  have hu : ξ.N ω (⋃ n, A ∩ W n) = 0 := measure_iUnion_null fun n => hω n A hA
  refine measure_mono_null ?_ (measure_union_null htime hu)
  intro a ha
  rcases le_or_gt a.1.1 0 with hneg | hpos
  · exact Or.inl hneg
  · have hmem : a ∈ ⋃ n, spanningSets ξ.intensity n := by
      rw [iUnion_spanningSets]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    exact Or.inr (mem_iUnion.mpr ⟨n,ha,hn,hpos⟩)

/-- The first truncated sum is absolutely integrable with respect to the
sample measure. Hence all its nonzero terms are bounded on that sample. -/
theorem ae_eventually_no_large_marks (ξ : Noise d P) {H : Field d Ω}
    (h : ξ.finiteApproximants H) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ξ.N ω {a | (n : ℝ) < |H (a.1,ω) * a.2|} = 0 := by
  filter_upwards [h, ξ.ae_null_of_lt_one] with ω hω hgap
  let f := fun a : ST d × ℝ => above 0 (H (a.1,ω) * a.2)
  have hf : Integrable f (ξ.N ω) := (hω.2 0).1
  have hfin : (∫⁻ a, ‖f a‖ₑ ∂ξ.N ω) < ∞ := hf.hasFiniteIntegral
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hfin.ne
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with n hmn hn
  have hbound : (n : ℝ≥0∞) * ξ.N ω {a | (n : ℝ≥0∞) ≤ ‖f a‖ₑ} < n :=
    (mul_meas_ge_le_lintegral₀ hf.aemeasurable.eNorm n).trans_lt
      (hm.trans_le (Nat.cast_le.mpr hmn))
  have hsmall : ξ.N ω {a | (n : ℝ≥0∞) ≤ ‖f a‖ₑ} < 1 :=
    lt_of_not_ge fun hge => (not_lt_of_ge (le_mul_of_one_le_right' hge)) hbound
  refine measure_mono_null ?_ (hgap _ hsmall)
  intro a ha
  change (n : ℝ) < |H (a.1,ω) * a.2| at ha
  have hcut : 1 / ((0 : ℕ) + 1 : ℝ) < |H (a.1,ω) * a.2| := by
    simpa using lt_of_le_of_lt (show (1 : ℝ) ≤ n by exact_mod_cast hn) ha
  change (n : ℝ≥0∞) ≤ ‖f a‖ₑ
  unfold f above
  rw [ite_eq_left hcut, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ha.le

end LevyIntegration.Noise
