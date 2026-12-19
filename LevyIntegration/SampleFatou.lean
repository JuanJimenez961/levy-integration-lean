module

public import LevyIntegration.Extension

@[expose] public section

/-!
# Passing the sample bounds to the limit

Apply Fatou first for each sample measure and then for the probability
measure. Taking the minimum with one commutes with the lower limit.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : Noise d P) {H : Field d Ω}

private theorem marked_fatou {f : ℕ → Ω → Mark d → ℝ≥0∞}
    (hm : ∀ j ω, Measurable (f j ω))
    (hp : ∀ j, ξ.MarkedPredictable (f j))
    (ht : ∀ ω a, Tendsto (fun j => f j ω a) atTop (𝓝 (sampled H ω a)))
    {C : ℝ≥0∞} (hb : ∀ j, (∫⁻ ω, min 1 (∫⁻ a, f j ω a ∂ξ.N ω) ∂P) ≤ C) :
    (∫⁻ ω, min 1 (∫⁻ a, sampled H ω a ∂ξ.N ω) ∂P) ≤ C := by
  let M := fun j ω => min 1 (∫⁻ a, f j ω a ∂ξ.N ω)
  have hM (j) : AEMeasurable (M j) P :=
    aemeasurable_const.min (hp j).aemeasurable
  calc
    _ ≤ ∫⁻ ω, liminf (fun j => M j ω) atTop ∂P := by
      apply lintegral_mono
      intro ω
      have h : (∫⁻ a, sampled H ω a ∂ξ.N ω) ≤
          liminf (fun j => ∫⁻ a, f j ω a ∂ξ.N ω) atTop := by
        refine le_trans ?_ (lintegral_liminf_le (fun j => hm j ω))
        exact lintegral_mono fun a => (ht ω a).liminf_eq.ge
      exact (min_le_min le_rfl h).trans_eq (inf_liminf (1:ℝ≥0∞))
    _ ≤ liminf (fun j => ∫⁻ ω, M j ω ∂P) atTop := lintegral_liminf_le' hM
    _ ≤ C := liminf_le_of_frequently_le (Eventually.of_forall hb).frequently

/-- Pointwise convergence of predictable fields preserves the uniform
bound on their capped sample energies. -/
theorem sample_fatou {S : ℕ → Field d Ω} (hp : ∀ j, ξ.Predictable (S j))
    (ht : ∀ z, Tendsto (fun j => S j z) atTop (𝓝 (H z))) {C : ℝ≥0∞}
    (hb : ∀ j, (∫⁻ ω, min 1 (∫⁻ a, sampled (S j) ω a ∂ξ.N ω) ∂P) ≤ C) :
    (∫⁻ ω, min 1 (∫⁻ a, sampled H ω a ∂ξ.N ω) ∂P) ≤ C := by
  refine ξ.marked_fatou (f := fun j => sampled (S j)) ?_ ?_ ?_ hb
  · intro j ω
    exact (measurable_const.min ((hp j).jump.path ω).eNorm).pow_const _
  · intro j
    exact (hp j).jump.test_enn (f := fun x => (min 1 ‖x‖ₑ) ^ (2:ℝ)) (by fun_prop)
  · intro ω a
    exact (tendsto_const_nhds.min ((ht (a.1,ω)).mul_const a.2).eNorm).ennrpow_const 2

/-- A uniform estimate for the retained jumps passes to all jumps. -/
theorem retained_fatou (hH : ξ.Predictable H) {C : ℝ≥0∞}
    (hb : ∀ j, (∫⁻ ω, min 1 (∫⁻ a, min 1 (‖retain (jump H) j ω a‖ₑ ^ (2:ℕ))
      ∂ξ.N ω) ∂P) ≤ C) :
    (∫⁻ ω, min 1 (∫⁻ a, sampled H ω a ∂ξ.N ω) ∂P) ≤ C := by
  refine ξ.marked_fatou (f := fun j ω a => min 1 (‖retain (jump H) j ω a‖ₑ ^ (2:ℕ)))
    ?_ ?_ ?_ hb
  · intro j ω
    exact measurable_const.min (((hH.jump.truncate j).path ω).eNorm.pow_const _)
  · intro j
    exact (hH.jump.truncate j).test_enn (f := fun x => min 1 (‖x‖ₑ ^ (2:ℕ))) (by fun_prop)
  · intro ω a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_above (H (a.1,ω)*a.2)] with j hj
    simp only [retain, hj, sampled, ENNReal.rpow_two, min_pow, one_pow, jump]

end LevyIntegration.Noise
