module

public import LevyIntegration.Process.Stopping

@[expose] public section

/-!
# Predictable stochastic intervals

The interval (0,τ] is predictable for any stopping time, possibly infinite.
The endpoint convention retains the jump at τ.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {I : Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0}

theorem predictable_stochastic_interval (hτ : IsStoppingTime ξ.F τ) :
    MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω | ↑z.1 ≤ τ z.2} := by
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have he : {z : ℝ≥0 × Ω | ↑z.1 ≤ τ z.2} =
      (⋃ s ∈ D, Ioi s ×ˢ {ω | τ ω ≤ s})ᶜ := by
    ext z
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,mem_prod,mem_Ioi]
    constructor
    · rintro hz ⟨s,_,hs,hl⟩
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr hs)) (hz.trans hl)
    · contrapose!
      intro hz
      cases he : τ z.2 with
      | top => rw [he] at hz; exact (not_top_lt hz).elim
      | coe t =>
        rw [he, WithTop.coe_lt_coe] at hz
        obtain ⟨s,hs,h₁,h₂⟩ := hd.exists_between hz
        exact ⟨s,hs,h₂,WithTop.coe_le_coe.mpr h₁.le⟩
  rw [he]
  exact (MeasurableSet.biUnion hc fun s _ => measurableSet_predictable_Ioi_prod (hτ s)).compl

/-- Restrict the integrand to (0,τ]. -/
def stopAt (τ : Ω → WithTop ℝ≥0) (H : Field d Ω) : Field d Ω :=
  {z : ST d × Ω | 0 < z.1.1 ∧ (z.1.1.toNNReal : WithTop ℝ≥0) ≤ τ z.2}.indicator H

theorem Predictable.stopAt (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ) :
    ξ.Predictable (Noise.stopAt τ H) := by
  refine ⟨hH.measurable.indicator ?_, ?_⟩
  · have hm : MeasurableSet {z : ST d × Ω | (0:ℝ) < z.1.1} :=
      measurableSet_lt measurable_const measurable_fst.fst
    have h : Measurable fun z : ST d × Ω => (z.1.1.toNNReal : WithTop ℝ≥0) := by
      fun_prop
    exact hm.inter (measurableSet_le h (hτ.measurable'.comp measurable_snd))
  · have hm : MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω |
        0 < (z.1:ℝ) ∧ ((z.1:ℝ).toNNReal : WithTop ℝ≥0) ≤ τ z.2} := by
      simp only [Real.toNNReal_coe]
      exact (measurableSet_lt measurable_const
        (measurable_coe_nnreal_real.comp ξ.predictable_time)).inter
          (predictable_stochastic_interval hτ)
    exact hH.predictable.indicator (hm.preimage measurable_fst)

theorem LocallyAdmissible.stopAt (ha : ξ.LocallyAdmissible H) (τ : Ω → WithTop ℝ≥0) :
    ξ.LocallyAdmissible (Noise.stopAt τ H) := by
  refine fun t => ξ.admissible_mono (ha t) fun z => ?_
  unfold upTo
  by_cases hz : 0 < z.1.1 ∧ z.1.1 ≤ (t : ℝ)
  · simp only [indicator, mem_ofPred_eq, hz]
    exact abs_indicator_le _ _ _
  · simp [indicator,hz]

omit [MeasurableSpace Ω] in
theorem upTo_stopAt (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (H : Field d Ω)
    (y : ST d) (ω : Ω) :
    upTo t (stopAt τ H) (y,ω) = upTo (min (↑t : WithTop ℝ≥0) (τ ω)).untopA H (y,ω) := by
  have hn : min (↑t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top t))
  simp only [upTo, stopAt, indicator, mem_ofPred_eq, ← Real.toNNReal_le_iff_le_coe,
    WithTop.le_untopA_iff hn, le_min_iff, WithTop.coe_le_coe]
  split_ifs <;> grind

/-- Before τ the stopped integral equals the original integral at each fixed time. -/
theorem IsIntegralProcess.before_stop (hX : ξ.IsIntegralProcess H X)
    (hY : ξ.IsIntegralProcess (stopAt τ H) Y) (hτ : IsStoppingTime ξ.F τ) (t : ℝ≥0) :
    Y t =ᵐ[P.restrict {ω | ↑t ≤ τ ω}] X t := by
  refine (hY t).locality (hX t) (ξ.F.le _ _ (hτ.measurableSet_ge t)) ?_
  intro ω hω y
  rw [upTo_stopAt, min_eq_left (show ↑t ≤ τ ω from hω)]
  rfl

end LevyIntegration.Noise
