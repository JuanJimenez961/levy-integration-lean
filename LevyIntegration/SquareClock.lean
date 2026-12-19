module

public import LevyIntegration.Extension

@[expose] public section

/-! # Stopping the second characteristic -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section
namespace LevyIntegration
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω}

/-- The integral on (0,s) is known at time s. Use the trace of the
predictable σ-algebra on [0,s], and clamp times to that interval. -/
private theorem sq_measurable_past (hH : ξ.Predictable H) (s : ℝ≥0) :
    Measurable[ξ.F s] (past (scaledMoment ξ.ν 2 ∘ H) s) := by
  let c : ℝ → Iic s := fun t => ⟨min t.toNNReal s, min_le_right t.toNNReal s⟩
  have mc : Measurable c := by
    exact ((show Measurable (fun t : ℝ => t.toNNReal) by fun_prop).min
      measurable_const).subtype_mk
  let B : ST d × Ω → ℝ≥0∞ := fun z =>
    scaledMoment ξ.ν 2 (H ((((c z.1.1).val : ℝ),z.1.2), z.2))
  have mb : Measurable[(inferInstance : MeasurableSpace (ST d)).prod (ξ.F s)] B := by
    have hp := hH.predictable
    rw [← BorelSpace.measurable_eq] at hp
    let _ := ξ.sigmaFinite
    have mchar := measurable_scaledMoment ξ.ν 2
    have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := s)
    let : MeasurableSpace Ω := ξ.F s
    exact mchar.comp (hp.comp
      ((mi.comp
        ((mc.comp measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.snd))
  have he : past (scaledMoment ξ.ν 2 ∘ H) s =
      fun ω => ∫⁻ y, B (y,ω) ∂window d s := by
    funext ω
    unfold past
    rw [window_eq]
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := (s : ℝ))))] with y hy
    have hc : ((c y.1).val : ℝ) = y.1 := by
      dsimp only [c]
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hy.2.le), Real.coe_toNNReal _ hy.1.le]
    simp only [B, hc, Function.comp_apply]
  rw [he]
  let : MeasurableSpace Ω := ξ.F s
  exact mb.lintegral_prod_left'

/-- The accumulated second characteristic is predictable, even without finiteness. -/
private theorem sq_accumulated (hH : ξ.Predictable H) :
    Measurable[ξ.F.predictable] fun z : ℝ≥0 × Ω =>
      past (scaledMoment ξ.ν 2 ∘ H) z.1 z.2 := by
  let A := scaledMoment ξ.ν 2 ∘ H
  have he : (fun z : ℝ≥0 × Ω => past A z.1 z.2) =
      (fun z => ⨆ r : ℚ, if (r:ℝ) < (z.1:ℝ) then past A r z.2 else 0) :=
    funext fun _ => past_eq_iSup _ _ _
  rw [he]
  apply Measurable.iSup
  intro r
  by_cases hr : 0 ≤ (r : ℝ)
  · let s := (r : ℝ).toNNReal
    have hs : (s : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr
    rw [← hs]
    apply measurable_of_Ioi
    intro b
    have he' : (fun z : ℝ≥0 × Ω => if (s : ℝ) < z.1 then past A s z.2 else 0) ⁻¹'
        Ioi b = Ioi s ×ˢ {ω | b < past A s ω} := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_prod, mem_ofPred_eq]
      split
      · next h => exact iff_and_self.mpr fun _ => h
      · next h => simp [show ¬ s < z.1 from h]
    rw [he']
    exact measurableSet_predictable_Ioi_prod (𝓕 := ξ.F)
      (measurableSet_lt measurable_const (sq_measurable_past hH s))
  · simp only [past, window_eq, Ioo_eq_empty_of_le (le_of_not_ge hr),
      Measure.restrict_empty, Measure.zero_prod, lintegral_zero_measure, ite_self]
    exact measurable_const


theorem Noise.Predictable.throughSquare (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (n : ℕ) : ξ.Predictable ((LevyIntegration.throughLevel (scaledMoment ξ.ν 2 ∘ H) n).indicator G) := by
  let _ := ξ.sigmaFinite
  refine ⟨hG.measurable.indicator (measurable_throughLevel
    ((measurable_scaledMoment ξ.ν 2).comp hH.measurable) n), ?_⟩
  have hm := measurableSet_lt (sq_accumulated hH) (measurable_const (a := (n : ℝ≥0∞)))
  exact hG.predictable.indicator (hm.preimage measurable_fst)

omit [MeasurableSpace Ω] in
theorem stopped_square_mass {ω : Ω} {ν : Measure ℝ}
    (hf : (∫⁻ y, scaledMoment ν 2 (H (y,ω)) ∂base d) ≠ ∞) (n : ℕ) :
    (∫⁻ y in {y | (y,ω) ∈ throughLevel (scaledMoment ν 2 ∘ H) n},
      scaledMoment ν 2 (H (y,ω)) ∂base d) ≤ n := by
  refine le_trans (lintegral_mono_set ?_) (stopped_mass_all (scaledMoment ν 2 ∘ H) n ω)
  exact fun y hy => (throughLevel_iff_beforeLevel hf n y).mp hy

end LevyIntegration
