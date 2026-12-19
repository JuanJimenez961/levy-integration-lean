module

public import LevyIntegration.LargeMarks
public import LevyIntegration.Characteristic

@[expose] public section

/-! # Absolute integrability of the ordinary cutoff integrals -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace LevyIntegration

/-- A transformed jump retained at level n costs at most (n+1)² times
its truncated square in the count. -/
theorem above_count_bound (n : ℕ) (x : ℝ) :
    (if 1 / ((n : ℝ) + 1) < |x| then (1 : ℝ≥0∞) else 0) ≤
      ((n : ℝ≥0∞) + 1) ^ (2 : ℝ) * (min 1 ‖x‖ₑ) ^ (2 : ℝ) := by
  split
  · rename_i h
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.one_le_rpow _ (by norm_num)
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    refine le_min le_add_self ?_
    have h' := ENNReal.ofReal_le_ofReal ((div_lt_iff₀' (by positivity)).mp h).le
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ← Real.eNorm_eq_ofReal_abs] at h'
    exact h'
  · exact zero_le

private theorem retained_compensator_le (n : ℕ) (x : ℝ) :
    ‖χ (above n x)‖ₑ ≤ ((n : ℝ≥0∞) + 1) ^ (2 : ℝ) * (min 1 ‖x‖ₑ) ^ (2 : ℝ) := by
  refine le_trans ?_ (above_count_bound n x)
  by_cases h : 1 / ((n : ℝ) + 1) < |x|
  · rw [ite_eq_left h, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_χ_le_one _)
  · simp only [above, ite_eq_right h]
    simp [χ]

/-- On a sample with integer counts and finitely many jumps larger than one,
the transformed jump sizes are essentially bounded. -/
private theorem bounded_of_finite_large_count {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hgap : ∀ A : Set X, μ A < 1 → μ A = 0)
    (hfin : μ {x | 1 < |f x|} ≠ ∞) :
    ∃ m : ℕ, ∀ᵐ x ∂μ, |f x| ≤ (m : ℝ) := by
  let A := fun m : ℕ => {x | (m : ℝ) < |f x|}
  have hm : ∀ m, MeasurableSet (A m) :=
    fun _ => measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hanti : Antitone A := fun i j hij x hx =>
    lt_of_le_of_lt (show (i : ℝ) ≤ j by exact_mod_cast hij) hx
  have h1 : μ (A 1) ≠ ∞ := by simpa only [A, Nat.cast_one] using hfin
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun m => (hm m).nullMeasurableSet) hanti ⟨1, h1⟩
  have hzero : (⋂ m, A m) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m, hmx⟩ := exists_nat_gt |f x|
    exact (not_lt_of_ge hmx.le) (mem_iInter.mp hx m)
  rw [hzero, measure_empty] at ht
  obtain ⟨m, hm'⟩ := (ht.eventually_lt_const zero_lt_one).exists
  refine ⟨m, ae_iff.mpr ?_⟩
  simpa only [not_le] using hgap (A m) hm'

private theorem retained_sum_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hgap : ∀ A : Set X, μ A < 1 → μ A = 0)
    (hcounts : ∀ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) < |f x|} ≠ ∞)
    (n : ℕ) : Integrable (fun x => above n (f x)) μ := by
  obtain ⟨m, hm⟩ := bounded_of_finite_large_count hf hgap (by simpa using hcounts 0)
  have hs : MeasurableSet {x | 1 / ((n : ℝ) + 1) < |f x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  apply (integrable_indicator_iff (f := f) hs).mpr
  apply (integrableOn_const (C := (m : ℝ)) (hcounts n)).mono' hf.aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using ae_restrict_of_ae hm

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The characteristic controls the drift and the compensators. The retained
sample sums are absolutely integrable once the retained counts are finite. -/
theorem Noise.finiteApproximants_of_counts (ξ : Noise d P) {H : Field d Ω}
    (hH : Measurable H) (ha : ξ.admissible H)
    (hcounts : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ξ.N ω {a | 1 / ((n : ℝ) + 1) < |H (a.1,ω) * a.2|} ≠ ∞) :
    ξ.finiteApproximants H := by
  let _ := ξ.sigmaFinite
  filter_upwards [ha, hcounts, ξ.ae_null_of_lt_one] with ω hω hnum hgap
  have hh : Measurable (fun y : ST d => H (y,ω)) :=
    hH.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (fun a : ST d × ℝ => H (a.1,ω) * a.2) :=
    (hh.comp measurable_fst).mul measurable_snd
  constructor
  · refine ⟨(ξ.measurable_drift.comp hh).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lt_top_iff_ne_top]
    exact ne_top_of_le_ne_top hω (lintegral_mono fun _ => le_self_add)
  intro n
  refine ⟨retained_sum_integrable hf hgap hnum n, ?_⟩
  have hab : Measurable (fun a : ST d × ℝ => above n (H (a.1,ω) * a.2)) :=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)) hf measurable_const
  refine ⟨(measurable_χ.comp hab).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lt_top_iff_ne_top]
  have hc : ((n : ℝ≥0∞) + 1) ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hω) ?_
  refine le_trans (b := ∫⁻ a : ST d × ℝ, ((n : ℝ≥0∞) + 1) ^ (2 : ℝ) *
    (min 1 ‖H (a.1,ω) * a.2‖ₑ) ^ (2 : ℝ) ∂ξ.intensity) ?_ ?_
  · exact lintegral_mono (fun a => retained_compensator_le n (H (a.1,ω) * a.2))
  have hmeas : Measurable (fun a : ST d × ℝ => (min 1 ‖H (a.1,ω) * a.2‖ₑ) ^ (2:ℝ)) :=
    (measurable_const.min hf.eNorm).pow_const _
  rw [lintegral_const_mul' _ _ hc, Noise.intensity, lintegral_prod _ hmeas.aemeasurable]
  exact mul_le_mul' le_rfl (lintegral_mono fun _ => le_add_self)

end LevyIntegration
