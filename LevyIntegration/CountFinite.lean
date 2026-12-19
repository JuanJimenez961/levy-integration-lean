module

public import LevyIntegration.Sample
public import LevyIntegration.Approximants

@[expose] public section

/-!
# Finitely many transformed jumps above any fixed threshold
-/
open MeasureTheory Set
open scoped ENNReal
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}

theorem Noise.counts_of_sampled (hH : Measurable H)
    (hi : ∀ᵐ ω ∂P, (∫⁻ a, sampled H ω a ∂ξ.N ω) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ξ.N ω {a | 1 / ((n:ℝ)+1) < |H (a.1,ω) * a.2|} ≠ ∞ := by
  filter_upwards [hi] with ω hω
  intro n
  let c := ((n:ℝ≥0∞)+1)^(2:ℝ)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  have hm : Measurable fun a : ST d × ℝ => H (a.1,ω) :=
    hH.comp (measurable_fst.prodMk measurable_const)
  have hs : MeasurableSet {a : ST d × ℝ | 1 / ((n:ℝ)+1) < |H (a.1,ω) * a.2|} := measurableSet_lt (measurable_const (a := 1 / ((n:ℝ)+1)))
    (continuous_abs.measurable.comp (hm.mul measurable_snd))
  rw [← setLIntegral_one, ← lintegral_indicator hs]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hω) ?_
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro a
  simpa only [indicator, mem_ofPred_eq, c, sampled] using above_count_bound n (H (a.1,ω)*a.2)

end LevyIntegration
