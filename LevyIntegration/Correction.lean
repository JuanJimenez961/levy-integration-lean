module

public import LevyIntegration.RealMark

@[expose] public section

/-!
# Convergence of the cutoff correction

Where the two jump sizes agree the correction costs at most the p-th
power of the retained size. Their disagreement has finite measure, so
the bounded difference of the two truncations is integrable there.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration

def adjust (p r g : ℝ) : ℝ := (if 1 ≤ p then r else 0) - χ g

variable {p : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {r g : X → ℝ}

theorem measurable_adjust (p : ℝ) (hr : Measurable r) (hg : Measurable g) :
    Measurable (fun a => adjust p (r a) (g a)) := by
  unfold adjust
  split
  · exact hr.sub (measurable_χ.comp hg)
  · exact measurable_const.sub (measurable_χ.comp hg)

theorem abs_adjust_self (hp : 0 < p) (w : ℝ) : |adjust p w w| ≤ |w| ^ p := by
  by_cases hw : |w| ≤ 1
  · rw [adjust, show χ w = w from ite_eq_left hw]
    split
    · rw [sub_self, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · rename_i h
      rw [zero_sub, abs_neg]
      by_cases hz : w = 0
      · simp [hz, Real.zero_rpow hp.ne']
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hw (le_of_not_ge h)
  · rw [adjust, show χ w = 0 from ite_eq_right hw, sub_zero]
    split
    · exact Real.self_le_rpow_of_one_le (le_of_not_ge hw) (by assumption)
    · rw [abs_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _

omit [MeasurableSpace X] in
private theorem adjust_bound (hp : 0 < p) (r g : X → ℝ) (T : ℝ → ℝ)
    (hT : ∀ x, ‖T x‖ₑ ≤ ‖x‖ₑ) (a : X) :
    ‖adjust p (T (r a)) (T (g a))‖ ≤
      |r a| ^ p + {x | r x ≠ g x}.indicator (fun _ => (2 : ℝ)) a := by
  have ht : |T (r a)| ≤ |r a| := by
    simpa only [Real.norm_eq_abs] using eNorm_le_iff_norm_le.mp (hT (r a))
  have h₁ := (abs_adjust_self hp (T (r a))).trans
    (Real.rpow_le_rpow (abs_nonneg _) ht hp.le)
  rw [Real.norm_eq_abs]
  by_cases he : r a = g a
  · rw [indicator_of_notMem (show a ∉ {x | r x ≠ g x} from fun h => h he), add_zero, ← he]
    exact h₁
  · rw [indicator_of_mem (show a ∈ {x | r x ≠ g x} from he)]
    exact (abs_sub_le _ (χ (T (r a))) _).trans (add_le_add h₁
      ((abs_sub _ _).trans (by linarith [abs_χ_le_one (T (r a)), abs_χ_le_one (T (g a))])))

/-- Only the retained p-moment and the measure of the disagreement set
are needed for convergence of the compensation correction. -/
theorem tendsto_adjust (hp : 0 < p) (hr : Measurable r) (hg : Measurable g)
    (hf : (∫⁻ a, ‖r a‖ₑ ^ p ∂μ) ≠ ∞) (he : μ {a | r a ≠ g a} ≠ ∞) :
    Integrable (fun a => adjust p (r a) (g a)) μ ∧
      Tendsto (fun j => ∫ a, adjust p (above j (r a)) (above j (g a)) ∂μ)
        atTop (𝓝 (∫ a, adjust p (r a) (g a) ∂μ)) := by
  have hi : Integrable (fun a => |r a| ^ p) μ := by
    refine ⟨((continuous_abs.measurable.comp hr).pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq (a : X) : ‖|r a| ^ p‖ₑ = ‖r a‖ₑ ^ p := by
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, Real.eNorm_eq_ofReal_abs]
    simp_rw [heq]
    exact lt_top_iff_ne_top.mpr hf
  have hs : MeasurableSet {a | r a ≠ g a} := (measurableSet_eq_fun hr hg).compl
  have hj : Integrable ({a | r a ≠ g a}.indicator (fun _ => (2 : ℝ))) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const he)
  have hb := hi.add hj
  refine ⟨hb.mono' (measurable_adjust p hr hg).aestronglyMeasurable
    (ae_of_all _ (adjust_bound hp r g id fun _ => le_rfl)), ?_⟩
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (measurable_adjust p ((measurable_above j).comp hr)
      ((measurable_above j).comp hg)).aestronglyMeasurable) hb
    (fun j => ae_of_all _ (adjust_bound hp r g (above j) (above_le j))) ?_
  refine ae_of_all _ fun a => Filter.EventuallyEq.tendsto ?_
  filter_upwards [eventually_above (r a), eventually_above (g a)] with j hr' hg'
  simp only [hr', hg']

end LevyIntegration
