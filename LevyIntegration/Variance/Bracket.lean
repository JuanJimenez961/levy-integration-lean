module

public import LevyIntegration.Variance.Martingale
public import LevyIntegration.LevelPredictable

@[expose] public section

/-!
# Integrated variance

For an integrand with finite expected energy on each bounded time interval,
its integrated variance is predictable and almost surely continuous and
increasing. Together with the compensated-square martingale identity this
identifies the variance process of the integral.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω}


omit [MeasurableSpace Ω] in
private theorem square_mono (H : Field d Ω) {s t : ℝ≥0} (hst : s ≤ t) (z : ST d × Ω) :
    upTo s H z ^ 2 ≤ upTo t H z ^ 2 := by
  by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ (s:ℝ)
  · have h' : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ) := ⟨h.1,h.2.trans hst⟩
    simp [upTo,indicator,h,h']
  · simp only [upTo, indicator, mem_ofPred_eq, ite_eq_right h, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg _

omit [MeasurableSpace Ω] in
private theorem square_limit (H : Field d Ω) (ω : Ω) (t : ℝ≥0) :
    ∀ᵐ y ∂base d, Tendsto (fun s => upTo s H (y,ω)^2) (𝓝 t) (𝓝 (upTo t H (y,ω)^2)) := by
  have htime : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ (t : ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with y hy hpos
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hy with h|h
  · filter_upwards [(isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds h] with s hs
    have hs' : y.1 ≤ (s:ℝ) := le_of_lt hs
    simp [upTo, indicator, h.le, hs', show 0 < y.1 from hpos]
  · filter_upwards [(isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds h] with s hs
    have hs' : ¬ y.1 ≤ (s:ℝ) := not_le.mpr hs
    simp [upTo, indicator, not_le.mpr h, hs']

/-- The integrated variance starts at zero and has continuous increasing paths
outside a single null set. -/
theorem varianceProcess_paths (hH : ξ.Predictable H) (hE : LocallySquareIntegrable H P) :
    ∀ᵐ ω ∂P, ξ.varianceProcess H 0 ω = 0 ∧
      Monotone (fun t => ξ.varianceProcess H t ω) ∧
      Continuous (fun t => ξ.varianceProcess H t ω) := by
  let _ := ξ.isProbability
  have hi (n : ℕ) : ∀ᵐ ω ∂P, Integrable (fun y => upTo (n:ℝ≥0) H (y,ω)^2) (base d) :=
    (hE.memLp_two hH n).integrable_sq.prod_left_ae
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  have hm (t : ℝ≥0) : Measurable (fun y => upTo t H (y,ω)^2) :=
    ((hH.upTo t).measurable.comp measurable_prodMk_right).pow_const _
  have hb {s t : ℝ≥0} (hst : s ≤ t) : ∀ᵐ y ∂base d,
      ‖upTo s H (y,ω)^2‖ ≤ upTo t H (y,ω)^2 :=
    ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact square_mono H hst (y,ω)
  have ha (s : ℝ≥0) : Integrable (fun y => upTo s H (y,ω)^2) (base d) := by
    obtain ⟨n,hn⟩ := exists_nat_gt s
    exact (hω n).mono' (hm s).aestronglyMeasurable (hb hn.le)
  refine ⟨?_, ?_, ?_⟩
  · simp [varianceProcess,upTo,indicator,show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from
      fun _ h => not_lt_of_ge h.2 h.1]
  · intro s t hst
    exact mul_le_mul_of_nonneg_left (integral_mono (ha s) (ha t)
      (fun y => square_mono H hst (y,ω))) ENNReal.toReal_nonneg
  · rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    refine tendsto_const_nhds.mul ?_
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
      ((gt_mem_nhds hn).mono fun s hs => hb (le_of_lt hs))
      (hω n) (square_limit H ω t)

private def squareWeight (H : Field d Ω) (z : ST d × Ω) := ENNReal.ofReal (H z ^ 2)

omit [MeasurableSpace Ω] in
private theorem squareWeight_past (H : Field d Ω) (t : ℝ≥0) (ω : Ω) :
    past (squareWeight H) t ω =
      ∫⁻ y, ENNReal.ofReal (upTo t H (y,ω) ^ 2) ∂base d := by
  unfold past window
  rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
  have htime : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ (t : ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with y hy hpos
  by_cases h : y.1 < (t:ℝ)
  · simp [upTo, indicator, squareWeight, h, h.le, show 0 < y.1 from hpos]
  · simp [upTo, indicator, h, show ¬ y.1 ≤ (t:ℝ) from
      fun hle => h (lt_of_le_of_ne hle hy)]

private theorem squareWeight_meas (hH : ξ.Predictable H) (t : ℝ≥0) :
    Measurable[ξ.F t] (past (squareWeight H) t) := by
  have hm := hH.measurable_upTo t
  rw [funext (squareWeight_past H t)]
  let : MeasurableSpace Ω := ξ.F t
  exact (hm.pow_const (2:ℕ)).ennreal_ofReal.lintegral_prod_left'

private theorem squareWeight_predictable (hH : ξ.Predictable H) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω => past (squareWeight H) z.1 z.2) := by
  let A := squareWeight H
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
      (measurableSet_lt measurable_const (squareWeight_meas hH s))
  · simp only [past, window_eq, Ioo_eq_empty_of_le (le_of_not_ge hr),
      Measure.restrict_empty, Measure.zero_prod, lintegral_zero_measure, ite_self]
    exact measurable_const

/-- The accumulated variance is predictable. -/
theorem Predictable.varianceProcess_predictable (hH : ξ.Predictable H) :
    IsStronglyPredictable ξ.F (ξ.varianceProcess H) := by
  have he : Function.uncurry (ξ.varianceProcess H) = fun z : ℝ≥0 × Ω =>
      ξ.variance.toReal * (past (squareWeight H) z.1 z.2).toReal := by
    funext z
    change ξ.variance.toReal * (∫ y, Noise.upTo z.1 H (y,z.2) ^ 2 ∂base d) = _
    rw [squareWeight_past]
    have hm : Measurable (fun y => Noise.upTo z.1 H (y,z.2)) :=
      (hH.upTo z.1).measurable.comp measurable_prodMk_right
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hm.pow_const (2:ℕ)).aestronglyMeasurable]
  unfold IsStronglyPredictable
  rw [he]
  exact (measurable_const.mul (squareWeight_predictable hH).ennreal_toReal).stronglyMeasurable

end LevyIntegration.Noise
