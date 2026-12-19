module

public import LevyIntegration.Process.StoppedGap
public import LevyIntegration.Process.Maximal
public import LevyIntegration.Process.CutoffPaths

@[expose] public section

/-!
# Uniform convergence in probability on bounded intervals

First choose the localization level, then send both cutoff indices to infinity.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω}

private theorem eval_approx (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) (ht : τ ω ≤ ↑t) (j : ℕ) :
    ξ.approx (upTo (τ ω).untopA H) j ω = ξ.approx (stopAt τ (upTo t H)) j ω := by
  apply ξ.approx_eq_of_path_eq
  intro y
  rw [← min_eq_right ht, ← upTo_stopAt]
  simp only [upTo, stopAt, indicator]
  split_ifs <;> rfl

theorem LocallyAdmissible.cutoff_ucp (ha : ξ.LocallyAdmissible H) (hH : ξ.Predictable H)
    (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun ij : ℕ × ℕ => P {ω | ∃ t : ℝ≥0, t < n ∧
      ε < |ξ.approx (upTo t H) ij.1 ω - ξ.approx (upTo t H) ij.2 ω|}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have hp := hH.upTo n
  have hf := ha n
  obtain ⟨m,hm⟩ := ((level_compl_tendsto hp hf).eventually_lt_const hδ).exists
  have ht := retainedGap_tendsto (small_predictable hp hf m) (small_finite hp hf m)
  have ht' := (ENNReal.Tendsto.mul_const ht
    (b := (ENNReal.ofReal (ε^2))⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne'))).const_add (P (ξ.levelEvent (upTo n H) m)ᶜ)
  rw [zero_mul, add_zero] at ht'
  filter_upwards [ht'.eventually_lt_const hm] with ij hij
  let X := fun t ω => ξ.approx (upTo t H) ij.1 ω - ξ.approx (upTo t H) ij.2 ω
  have had : Adapted ξ.F X := fun t =>
    (hH.approx_adapted (ha t) ij.1).sub (hH.approx_adapted (ha t) ij.2)
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω) := by
    filter_upwards [ha.approx_cadlag hH] with ω hω
    intro t
    exact ((hω ij.1 t).1.sub (hω ij.2 t).1).mono Ioi_subset_Ici_self
  refine le_trans (maximal_lt (ξ := ξ) had hrc n ε _ ?_) hij.le
  intro τ hτ hb
  simp only [X, eval_approx (n : ℝ≥0) τ _ (hb _)]
  simpa only [div_eq_mul_inv] using cutoff_tail hp hf m ij.1 ij.2 he hτ

end LevyIntegration.Noise
