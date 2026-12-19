module

public import LevyIntegration.Extension
public import LevyIntegration.DriftNoise

@[expose] public section

/-!
# Necessity of the absolute drift condition

Orient the integrand by the sign of its transformed drift. Remove a
bounded piece, then test on larger windows in the remaining region.
The jump characteristic on this region tends to zero. Infinite drift
variation forces a large integral even after this removal.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω} {I : Ω → ℝ}

private def box (ξ : Noise d P) (H : Field d Ω) (j : ℕ) : Set (ST d × Ω) :=
  {z | z.1 ∈ spanningSets (base d) j ∧ ξ.characteristic (H z) ≤ j}

private theorem box_mono (ξ : Noise d P) (H : Field d Ω) : Monotone (box ξ H) :=
  fun _ _ h _ hz => ⟨spanningSets_mono h hz.1,hz.2.trans (Nat.cast_le.mpr h)⟩

private theorem box_eventually (ξ : Noise d P) (H : Field d Ω) (z : ST d × Ω) :
    ∀ᶠ j in atTop, z ∈ box ξ H j := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (ξ.characteristic_finite (H z))
  filter_upwards [eventually_mem_spanningSets (base d) z.1, eventually_ge_atTop k]
    with j h₁ h₂ using ⟨h₁,hk.le.trans (Nat.cast_le.mpr h₂)⟩

private theorem box_meas (hH : ξ.Predictable H) (j : ℕ) :
    MeasurableSet (box ξ H j) :=
  ((measurableSet_spanningSets (base d) j).preimage measurable_fst).inter
    (measurableSet_le (ξ.measurable_characteristic.comp hH.measurable) measurable_const)

private theorem box_pred (hH : ξ.Predictable H) (j : ℕ) :
    ξ.Predictable ((box ξ H j).indicator H) := by
  refine ⟨hH.measurable.indicator (box_meas hH j), ?_⟩
  have hp := hH.predictable
  rw [← BorelSpace.measurable_eq] at hp ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hp.indicator (((measurableSet_spanningSets (base d) j).preimage
    (ht.prodMk measurable_snd)).inter
    (measurableSet_le (ξ.measurable_characteristic.comp hp) measurable_const))

private theorem box_finite (ξ : Noise d P) (H : Field d Ω) (j : ℕ) (ω : Ω) :
    ξ.mass ((box ξ H j).indicator H) ω ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j)
    (measure_spanningSets_lt_top (base d) j).ne) ?_
  rw [← lintegral_indicator_const (measurableSet_spanningSets (base d) j)]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : (y,ω) ∈ box ξ H j
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ spanningSets (base d) j from hy.1)]
    exact hy.2
  · rw [indicator_of_notMem hy, ξ.characteristic_zero]
    exact zero_le

private theorem jumpMass_indicator (ξ : Noise d P) (H : Field d Ω)
    (A : Set (ST d × Ω)) (ω : Ω) :
    ξ.jumpMass (A.indicator H) ω ≤ ξ.jumpMass H ω := by
  refine lintegral_mono fun y => ?_
  by_cases h : (y,ω) ∈ A
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, scaled_sq_at_zero]
    exact zero_le

private def orient (ξ : Noise d P) (h : ℝ) : ℝ := if 0 ≤ ξ.drift h then h else -h

private theorem orient_meas (ξ : Noise d P) : Measurable (orient ξ) :=
  Measurable.ite (measurableSet_le measurable_const ξ.measurable_drift)
    measurable_id measurable_id.neg

private theorem drift_negate (ξ : Noise d P) (h : ℝ) : ξ.drift (-h) = -ξ.drift h := by
  have hc (z : ℝ) : χ (-z) = -χ z := by unfold χ; simp; split <;> simp
  have he : (fun z => χ (-h*z) - -h * χ z) = fun z => -(χ (h*z) - h * χ z) := by
    funext z
    rw [neg_mul, hc, neg_mul]
    ring
  unfold drift
  rw [he, integral_neg, mul_neg]
  ring

private theorem drift_orient (ξ : Noise d P) (h : ℝ) : ξ.drift (orient ξ h) = |ξ.drift h| := by
  unfold orient
  split
  · next h => exact (abs_of_nonneg h).symm
  · next h => rw [drift_negate, abs_of_neg (lt_of_not_ge h)]

private theorem jump_orient (ξ : Noise d P) (h : ℝ) :
    scaledMoment ξ.ν 2 (orient ξ h) = scaledMoment ξ.ν 2 h := by
  unfold orient
  split
  · rfl
  · simp only [scaledMoment, neg_mul, eNorm_neg]

private theorem char_orient (ξ : Noise d P) (h : ℝ) :
    ξ.characteristic (orient ξ h) = ξ.characteristic h := by
  unfold characteristic
  rw [drift_orient, jump_orient]
  simp [Real.eNorm_eq_ofReal_abs]


private def boxDrift (ξ : Noise d P) (H : Field d Ω) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y in {y | (y,ω) ∈ box ξ H j}, ‖ξ.drift (H (y,ω))‖ₑ ∂base d

private theorem box_drift_eq (hH : ξ.Predictable H) (j : ℕ) (ω : Ω) :
    boxDrift ξ H j ω =
      ‖∫ y, ξ.drift (orient ξ ((box ξ H j).indicator H (y,ω))) ∂base d‖ₑ := by
  let F := (box ξ H j).indicator H
  have hm : Measurable (fun y => ξ.drift (F (y,ω))) :=
    ξ.measurable_drift.comp ((box_pred hH j).measurable.comp measurable_prodMk_right)
  have hi : Integrable (fun y => ξ.drift (F (y,ω))) (base d) :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_def]
      exact lt_of_le_of_lt (lintegral_mono fun _ => le_self_add)
        (lt_top_iff_ne_top.mpr (box_finite ξ H j ω))⟩
  simp_rw [drift_orient]
  have hn : 0 ≤ᵐ[base d] fun y => |ξ.drift (F (y,ω))| := ae_of_all _ fun _ => abs_nonneg _
  rw [Real.eNorm_of_nonneg (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal hi.abs hn]
  have hb : MeasurableSet {y | (y,ω) ∈ box ξ H j} :=
    (box_meas hH j).preimage measurable_prodMk_right
  unfold boxDrift
  rw [← lintegral_indicator hb]
  refine lintegral_congr fun y => ?_
  unfold F
  by_cases hy : (y,ω) ∈ box ξ H j
  · rw [indicator_of_mem (show y ∈ {y | (y,ω) ∈ box ξ H j} from hy), indicator_of_mem hy]
    exact Real.eNorm_eq_ofReal_abs _
  · rw [indicator_of_notMem (show y ∉ {y | (y,ω) ∈ box ξ H j} from hy),
      indicator_of_notMem hy]
    simp [drift, show χ 0 = 0 by simp [χ]]

private theorem mass_infinite_boxes (hH : ξ.Predictable H)
    {ω : Ω} (hs : ξ.jumpMass H ω ≠ ∞) (hm : ξ.mass H ω = ∞) :
    ∃ j, 2 < boxDrift ξ H j ω := by
  have hd : (∫⁻ y, ‖ξ.drift (H (y,ω))‖ₑ ∂base d) = ∞ := by
    by_contra h
    apply (ENNReal.add_ne_top.mpr ⟨h,hs⟩)
    have me : Measurable fun y => ‖ξ.drift (H (y,ω))‖ₑ :=
      (ξ.measurable_drift.comp (hH.measurable.comp measurable_prodMk_right)).eNorm
    unfold jumpMass
    rw [← lintegral_add_left me]
    exact hm
  let E : ℕ → Set (ST d) := fun j => {y | (y,ω) ∈ box ξ H j}
  have he : (⋃ j, E j) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr (box_eventually ξ H (y,ω)).exists
  have hE : Monotone E := fun _ _ hij _ hy => box_mono ξ H hij hy
  apply lt_iSup_iff.mp
  change 2 < ⨆ j, ∫⁻ y in E j, ‖ξ.drift (H (y,ω))‖ₑ ∂base d
  rw [← setLIntegral_iUnion_of_directed _ hE.directed_le, he, Measure.restrict_univ, hd]
  norm_num

private theorem box_test_bound {C : ℝ≥0}
    (hc : ∀ {G : Field d Ω} {J : Ω → ℝ}, ξ.Predictable G → ξ.IsIntegral G J →
      P {ω | (2:ℝ≥0∞) ≤ ‖∫ y, ξ.drift (G (y,ω)) ∂base d‖ₑ} ≤
        (∫⁻ ω, min 1 ‖J ω‖ₑ ∂P) + (C : ℝ≥0∞) * ∫⁻ ω, min 1 (ξ.jumpMass G ω) ∂P)
    (hH : ξ.Predictable H) (hs : ∀ᵐ ω ∂P, ξ.jumpMass H ω ≠ ∞) {b : ℝ≥0∞}
    (hb : ∀ (F : Field d Ω) (I : Ω → ℝ), ξ.Predictable F → ξ.admissible F →
      (∀ z, |F z| ≤ |H z|) → ξ.IsIntegral F I → (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ b) :
    P {ω | ξ.mass H ω = ∞} ≤ b + C * ∫⁻ ω, min 1 (ξ.jumpMass H ω) ∂P := by
  let E : ℕ → Set Ω := fun j => {ω | 2 < boxDrift ξ H j ω}
  have he : Monotone E := by
    intro i j hij ω hw
    refine lt_of_lt_of_le (show 2 < boxDrift ξ H i ω from hw) ?_
    change boxDrift ξ H i ω ≤ boxDrift ξ H j ω
    exact lintegral_mono_set (s := {y | (y,ω) ∈ box ξ H i}) (t := {y | (y,ω) ∈ box ξ H j}) fun _ hy => box_mono ξ H hij hy
  refine le_trans (measure_mono_ae (t := ⋃ j, E j) ?_) ?_
  · filter_upwards [hs] with ω hω
    exact fun h => mem_iUnion.mpr (mass_infinite_boxes hH hω h)
  rw [he.measure_iUnion]
  refine iSup_le fun j => ?_
  let G := (box ξ H j).indicator H
  let F := orient ξ ∘ G
  have hp : ξ.Predictable F := (box_pred hH j).comp (orient_meas ξ)
  have ha : ξ.admissible F := by
    refine ae_of_all _ fun ω => ?_
    simp only [F, Function.comp_apply, char_orient]
    exact box_finite ξ H j ω
  have hd (z : ST d × Ω) : |F z| ≤ |H z| := by
    have h : |G z| ≤ |H z| := by
      unfold G indicator
      split <;> simp
    unfold F Function.comp orient
    split <;> simpa only [abs_neg] using h
  obtain ⟨I,hI⟩ := integral_exists hp ha
  refine le_trans (measure_mono ?_) ((hc hp hI).trans
    (add_le_add (hb F I hp ha hd hI) (mul_le_mul' le_rfl (lintegral_mono fun ω => ?_))))
  · intro ω hω
    exact le_of_lt (lt_of_lt_of_eq hω (box_drift_eq hH j ω))
  · refine min_le_min le_rfl ?_
    unfold jumpMass F
    simp only [Function.comp_apply, jump_orient]
    exact jumpMass_indicator ξ H _ ω


private def outside (ξ : Noise d P) (H : Field d Ω) (n : ℕ) : Field d Ω :=
  H - (box ξ H n).indicator H

private theorem outside_le (ξ : Noise d P) (H : Field d Ω) (n : ℕ) (z : ST d × Ω) :
    |outside ξ H n z| ≤ |H z| := by
  unfold outside indicator
  rw [Pi.sub_apply]
  split <;> simp

private theorem jump_outside_le (ξ : Noise d P) (H : Field d Ω) (n : ℕ) (z : ST d × Ω) :
    scaledMoment ξ.ν 2 (outside ξ H n z) ≤ scaledMoment ξ.ν 2 (H z) := by
  unfold outside indicator
  rw [Pi.sub_apply]
  split <;> simp [scaled_sq_at_zero]

private theorem outside_pred (hH : ξ.Predictable H) (n : ℕ) :
    ξ.Predictable (outside ξ H n) := hH.sub (box_pred hH n)

private theorem outside_infinite (hH : ξ.Predictable H) (n : ℕ) (ω : Ω)
    (h : ξ.mass H ω = ∞) : ξ.mass (outside ξ H n) ω = ∞ := by
  by_contra hh
  apply (ENNReal.add_ne_top.mpr ⟨box_finite ξ H n ω,hh⟩)
  unfold mass
  have hm : Measurable (fun y => ξ.characteristic ((box ξ H n).indicator H (y,ω))) :=
    ξ.measurable_characteristic.comp ((box_pred hH n).measurable.comp measurable_prodMk_right)
  rw [← lintegral_add_left hm]
  refine Eq.trans ?_ h
  refine lintegral_congr fun y => ?_
  unfold outside indicator
  rw [Pi.sub_apply]
  split <;> simp [ξ.characteristic_zero]

private theorem outside_vanish (hH : ξ.Predictable H) (hs : ∀ᵐ ω ∂P, ξ.jumpMass H ω ≠ ∞) :
    Tendsto (fun n => ∫⁻ ω, min 1 (ξ.jumpMass (outside ξ H n) ω) ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  suffices h : Tendsto (fun n => ∫⁻ ω, min 1 (ξ.jumpMass (outside ξ H n) ω) ∂P)
      atTop (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) by simpa using h
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.min (jumpMass_meas (outside_pred hH n)))
    (fun n => ae_of_all _ fun ω => min_le_left _ _) (by simp) ?_
  filter_upwards [hs] with ω hω
  have ht : Tendsto (fun n => ξ.jumpMass (outside ξ H n) ω) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := base d)]
    refine tendsto_lintegral_of_dominated_convergence
      (fun y => scaledMoment ξ.ν 2 (H (y,ω)))
      (fun n => (measurable_scaledMoment ξ.ν 2).comp
        ((outside_pred hH n).measurable.comp measurable_prodMk_right))
      (fun n => ae_of_all _ fun y => jump_outside_le ξ H n (y,ω)) hω
      (ae_of_all _ fun y => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [box_eventually ξ H (y,ω)] with n hn
    simp only [outside, Pi.sub_apply, indicator_of_mem hn, sub_self, scaled_sq_at_zero]
  simpa only [min_eq_right (show (0:ℝ≥0∞) ≤ 1 from zero_le)] using
    (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min ht

/-- Control failure of the characteristic condition by the Daniell mean,
once the truncated second characteristic is finite almost surely. -/
theorem bad_drift_le_mean (hH : ξ.Predictable H)
    (hs : ∀ᵐ ω ∂P, (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) ≠ ∞)
    (hb : ∀ (F : Field d Ω) (I : Ω → ℝ), ξ.Predictable F → ξ.admissible F →
      (∀ z, |F z| ≤ |H z|) → ξ.IsIntegral F I →
      (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ ξ.daniellMean H) :
    P {ω | ξ.mass H ω = ∞} ≤ ξ.daniellMean H := by
  obtain ⟨C,hC⟩ := ξ.drift_tail
  have ht := (ENNReal.Tendsto.const_mul (outside_vanish hH hs)
    (.inr (ENNReal.coe_ne_top (r := C)))).const_add (ξ.daniellMean H)
  rw [mul_zero,add_zero] at ht
  refine ge_of_tendsto' ht (fun n => ?_)
  have hf : ∀ᵐ ω ∂P, ξ.jumpMass (outside ξ H n) ω ≠ ∞ :=
    hs.mono fun ω hw => ne_top_of_le_ne_top hw (lintegral_mono fun y =>
      jump_outside_le ξ H n (y,ω))
  exact (measure_mono (fun ω hw => outside_infinite hH n ω hw)).trans
    (box_test_bound hC (outside_pred hH n) hf fun F I hp ha hd =>
      hb F I hp ha fun z => (hd z).trans (outside_le ξ H n z))

theorem bad_drift_le (hH : ξ.Predictable H)
    (hs : ∀ᵐ ω ∂P, (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) ≠ ∞)
    (hb : ∀ (F : Field d Ω) (I : Ω → ℝ), ξ.Predictable F → ξ.admissible F →
      (∀ z, |F z| ≤ |H z|) → ξ.IsIntegral F I →
      (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ ξ.daniellMean H) :
    P {ω | ξ.mass H ω = ∞} ≤ 2 * ξ.daniellMean H := by
  rw [two_mul]
  exact (bad_drift_le_mean hH hs hb).trans le_self_add

end LevyIntegration.Noise
