module

public import LevyIntegration.Quadratic.Clamp

@[expose] public section

/-! # Quadratic variation with a continuous limiting clock -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

theorem finite_max_inMeasure {ι : Type*} (s : Finset ι)
    {F : ι → ℕ → Ω → ℝ} {G : ι → Ω → ℝ}
    (h : ∀ i ∈ s, TendstoInMeasure P (F i) atTop (G i)) :
    TendstoInMeasure P
      (fun n ω => NNReal.toReal (s.sup fun i => ‖F i n ω - G i ω‖₊)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht := tendsto_finsetSum (f := fun i n => P {ω | ε ≤ ‖F i n ω - G i ω‖})
    (a := fun _ => 0) s (fun i hi => tendstoInMeasure_iff_norm.mp (h i hi) ε hε)
  rw [Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_biUnion_finset_le s
    (fun i => {ω | ε ≤ ‖F i n ω - G i ω‖}))
  intro ω hω
  simp only [mem_ofPred_eq,sub_zero,Real.norm_of_nonneg (NNReal.coe_nonneg _)] at hω
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he,not_le.mpr hε] at hω
  obtain ⟨i,hi,he⟩ := s.exists_mem_eq_sup hs (fun i => ‖F i n ω - G i ω‖₊)
  rw [he,coe_nnNorm] at hω
  exact mem_iUnion₂.mpr ⟨i,hi,hω⟩

/-- A fixed-time convergence test for a continuous path and continuous
candidate quadratic variation. The test uses the original grid stopped at
the fixed time and allows the last increment to be shorter. -/
theorem gridVariation_of_continuous [IsFiniteMeasure P] (hT : 0 < T)
    {X A : Ω → ℝ → ℝ}
    (hx : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (ha : ∀ t, AEMeasurable (fun ω => A ω t) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (X ω) (Icc 0 T))
    (hd : ∀ᵐ ω ∂P, ContinuousOn (A ω) (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, TendstoInMeasure P (fun n ω => clampSum T (X ω) t n)
      atTop (fun ω => A ω t)) : GridVariation P T X A := by
  refine gridVariation_of_subseq hx ha ?_
  intro k hk
  have hf (m : ℕ) := finite_max_inMeasure (P := P) (Finset.range (m+2))
    (F := fun i n ω => clampSum T (X ω) (itoNode T m i) n)
    (G := fun i ω => A ω (itoNode T m i))
    (fun i hi => h _ (itoNode_mem hT (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  obtain ⟨l,hl,he⟩ := diagonal_zero hf hk
  refine ⟨l,hl,?_⟩
  filter_upwards [hc,hd,he] with ω hc' hd' he'
  exact prefixError_of_clampSum hT hc' hd' (hk.comp hl) he'

end LevyIntegration.Ito
