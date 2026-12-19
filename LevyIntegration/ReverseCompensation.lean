module

public import LevyIntegration.SquareClock

@[expose] public section

/-!
# Necessity of the second characteristic

First truncate to a deterministic finite window and bound the moment
density. Stop its integral when it reaches twice a prescribed level.
The second moment of the centered sample is then at most twice that
level. On paths of infinite characteristic and bounded sample, the
absolute centered sample eventually exceeds the level. Fatou's lemma
shows that such paths form a null event.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section
namespace LevyIntegration
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω}

omit [MeasurableSpace Ω] in
/-- A finite mass strictly above the level fills the stopped interval.
The infimum representation of the past excludes atoms in time. -/
private theorem mass_fills_level {A : ST d × Ω → ℝ≥0∞} {ω : Ω}
    (hf : (∫⁻ y, A (y,ω) ∂base d) ≠ ∞) {n : ℕ} (hn : 0 < n)
    (h : (n : ℝ≥0∞) < ∫⁻ y, A (y,ω) ∂base d) :
    (n : ℝ≥0∞) ≤ ∫⁻ y in {y | (y,ω) ∈ throughLevel A n}, A (y,ω) ∂base d := by
  let D := {t : ℝ | past A t ω < n}
  by_cases hb : BddAbove D
  · have hne : D.Nonempty := by
      refine ⟨0, ?_⟩
      simpa [D, past, window_eq] using hn
    have hsup : (n : ℝ≥0∞) ≤ past A (sSup D) ω := by
      rw [past_eq_iInf hf]
      apply le_iInf
      intro r
      exact le_of_not_gt fun h' => r.property.not_ge (le_csSup hb (show (r.val : ℝ) ∈ D from h'))
    refine hsup.trans (lintegral_mono_set ?_)
    intro y hy
    obtain ⟨r,hr,hyr⟩ := exists_lt_of_lt_csSup hne (show y.1 < sSup D from hy)
    exact lt_of_le_of_lt (lintegral_mono_set (fun _ hx => lt_trans hx hyr)) hr
  · refine h.le.trans (lintegral_mono' ?_ le_rfl)
    have he : {y | (y,ω) ∈ throughLevel A n} = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨r,hr,hyr⟩ := not_bddAbove_iff.mp hb y.1
      exact lt_of_le_of_lt (lintegral_mono_set (fun _ hx => lt_trans hx hyr)) hr
    rw [he, Measure.restrict_univ]

namespace Noise

private def sqclip (ξ : Noise d P) (H : Field d Ω) (k : ℕ) : Field d Ω :=
  {z : ST d × Ω | z.1 ∈ spanningSets (base d) k ∧
    scaledMoment ξ.ν 2 (H z) ≤ k}.indicator H

private theorem sqclip_pred (hH : ξ.Predictable H) (k : ℕ) :
    ξ.Predictable (ξ.sqclip H k) := by
  let _ := ξ.sigmaFinite
  have hm := measurable_scaledMoment ξ.ν 2
  have hd := measurableSet_spanningSets (base d) k
  refine ⟨hH.measurable.indicator ((hd.preimage measurable_fst).inter
    (measurableSet_le (hm.comp hH.measurable) measurable_const)), ?_⟩
  have hp := hH.predictable
  rw [← BorelSpace.measurable_eq] at hp ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hp.indicator ((hd.preimage (ht.prodMk measurable_snd)).inter
    (measurableSet_le (hm.comp hp) measurable_const))

private theorem sqclip_finite (ξ : Noise d P) (H : Field d Ω) (k : ℕ) (ω : Ω) :
    (∫⁻ y, scaledMoment ξ.ν 2 (ξ.sqclip H k (y,ω)) ∂base d) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
    (measure_spanningSets_lt_top (base d) k).ne) ?_
  rw [← lintegral_indicator_const (measurableSet_spanningSets (base d) k) (k : ℝ≥0∞)]
  apply lintegral_mono
  intro y
  dsimp only [sqclip]
  by_cases hy : (y,ω) ∈ {z : ST d × Ω | z.1 ∈ spanningSets (base d) k ∧ scaledMoment ξ.ν 2 (H z) ≤ k}
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ spanningSets (base d) k from hy.1)]
    exact hy.2
  · rw [indicator_of_notMem hy]
    exact le_trans (show scaledMoment ξ.ν 2 0 ≤ ξ.characteristic 0 from le_add_self)
      (by rw [ξ.characteristic_zero]; exact zero_le)

private theorem sqclip_tends (ξ : Noise d P) (H : Field d Ω) (z : ST d × Ω) :
    ∀ᶠ k : ℕ in atTop, ξ.sqclip H k z = H z := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (show z.1 ∈ ⋃ i, spanningSets (base d) i by rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (ξ.scaled_two_finite (H z))
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with k hik hjk
  exact indicator_of_mem (show z ∈ {w : ST d × Ω | w.1 ∈ spanningSets (base d) k ∧
    scaledMoment ξ.ν 2 (H w) ≤ k} from
    ⟨spanningSets_mono hik hi, hj.le.trans (Nat.cast_le.mpr hjk)⟩) H

private theorem sqclip_grows (hH : ξ.Predictable H) {ω : Ω}
    (hi : (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) = ∞) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, (n : ℝ≥0∞) <
      ∫⁻ y, scaledMoment ξ.ν 2 (ξ.sqclip H k (y,ω)) ∂base d := by
  let _ := ξ.sigmaFinite
  let f := fun k (y : ST d) => scaledMoment ξ.ν 2 (ξ.sqclip H k (y,ω))
  have hf : ∀ k, Measurable (f k) := fun k =>
    (measurable_scaledMoment ξ.ν 2).comp ((sqclip_pred hH k).measurable.comp measurable_prodMk_right)
  have ht : ∀ y, Tendsto (fun k => f k y) atTop (𝓝 (scaledMoment ξ.ν 2 (H (y,ω)))) := by
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ξ.sqclip_tends H (y,ω)] with k hk
    simp only [f, hk]
  have he := lintegral_liminf_le (u := atTop) (μ := base d) hf
  simp_rw [(ht _).liminf_eq, hi] at he
  exact eventually_lt_of_lt_liminf ((ENNReal.natCast_lt_top n).trans_le he)

private def sqstop (ξ : Noise d P) (H : Field d Ω) (k n : ℕ) : Field d Ω :=
  let G := ξ.sqclip H k
  (throughLevel (scaledMoment ξ.ν 2 ∘ G) n).indicator G

private def sqprobe (ξ : Noise d P) (H : Field d Ω) (k n : ℕ) : MarkField d Ω :=
  fun ω a => (sampled (ξ.sqstop H k n) ω a).toReal

private theorem sqprobe_pred (hH : ξ.Predictable H) (k n : ℕ) :
    ξ.RealPredictable (ξ.sqprobe H k n) :=
  ((sqclip_pred hH k).throughSquare (sqclip_pred hH k) n).jump.realtest
    (f := fun x => ((min 1 ‖x‖ₑ) ^ (2:ℝ)).toReal) (by fun_prop)

omit [MeasurableSpace Ω] in
private theorem sampled_le_one (H : Field d Ω) (ω : Ω) (a : Mark d) :
    sampled H ω a ≤ 1 :=
  ENNReal.rpow_le_one (min_le_left _ _) (by norm_num)

private theorem sqprobe_norm (ξ : Noise d P) (H : Field d Ω) (k n : ℕ) (ω : Ω) (a : Mark d) :
    ‖ξ.sqprobe H k n ω a‖ₑ = sampled (ξ.sqstop H k n) ω a := by
  rw [sqprobe, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (sampled_le_one _ _ _))]

private theorem sqprobe_le (ξ : Noise d P) (H : Field d Ω) (k n : ℕ) (ω : Ω) (a : Mark d) :
    ‖ξ.sqprobe H k n ω a‖ₑ ≤ sampled H ω a := by
  rw [sqprobe_norm]
  have h : ξ.sqstop H k n (a.1,ω) = H (a.1,ω) ∨ ξ.sqstop H k n (a.1,ω) = 0 := by
    dsimp only [sqstop, sqclip, indicator]
    split_ifs <;> simp
  rcases h with h|h
  · simp only [sampled, h, le_refl]
  · simp [sampled, h, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem sqprobe_mass (hH : ξ.Predictable H) (k n : ℕ) (ω : Ω) :
    (∫⁻ a, ‖ξ.sqprobe H k n ω a‖ₑ ∂ξ.intensity) =
      ∫⁻ y in {y | (y,ω) ∈ throughLevel (scaledMoment ξ.ν 2 ∘ ξ.sqclip H k) n},
        scaledMoment ξ.ν 2 (ξ.sqclip H k (y,ω)) ∂base d := by
  let _ := ξ.sigmaFinite
  let G := ξ.sqclip H k
  let D := throughLevel (scaledMoment ξ.ν 2 ∘ G) n
  have hm : MeasurableSet {y | (y,ω) ∈ D} :=
    (measurable_throughLevel ((measurable_scaledMoment ξ.ν 2).comp
      (sqclip_pred hH k).measurable) n).preimage (measurable_id.prodMk measurable_const)
  rw [intensity,lintegral_prod _ ((sqprobe_pred hH k n).path ω).eNorm.aemeasurable,
    ← lintegral_indicator hm]
  refine lintegral_congr fun y => ?_
  simp_rw [sqprobe_norm]
  change scaledMoment ξ.ν 2 (D.indicator G (y,ω)) = {y | (y,ω) ∈ D}.indicator
    (fun y => scaledMoment ξ.ν 2 (G (y,ω))) y
  by_cases hy : (y,ω) ∈ D
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (y,ω) ∈ D} from hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | (y,ω) ∈ D} from hy)]
    simp [scaledMoment, ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2 by norm_num)]

private theorem sqprobe_mass_le (hH : ξ.Predictable H) (k n : ℕ) (ω : Ω) :
    (∫⁻ a, ‖ξ.sqprobe H k n ω a‖ₑ ∂ξ.intensity) ≤ n := by
  rw [sqprobe_mass hH]
  exact stopped_square_mass (ξ.sqclip_finite H k ω) n

private theorem sqprobe_fills (hH : ξ.Predictable H) {ω : Ω}
    (hi : (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) = ∞) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, (∫⁻ a, ‖ξ.sqprobe H k n ω a‖ₑ ∂ξ.intensity) = n := by
  filter_upwards [sqclip_grows hH hi n] with k hk
  refine le_antisymm (sqprobe_mass_le hH k n ω) ?_
  rw [sqprobe_mass hH]
  exact mass_fills_level (ξ.sqclip_finite H k ω) hn hk

private theorem sqprobe_first (hH : ξ.Predictable H) (k n : ℕ) :
    (∫⁻ ω, ∫⁻ a, ‖ξ.sqprobe H k n ω a‖ₑ ∂ξ.intensity ∂P) ≤ n := by
  let _ := ξ.isProbability
  exact (lintegral_mono (sqprobe_mass_le hH k n)).trans (by simp)

private theorem sqprobe_second (hH : ξ.Predictable H) (k n : ℕ) :
    (∫⁻ ω, ‖ξ.centered (ξ.sqprobe H k n) ω‖ₑ ^ (2:ℝ) ∂P) ≤ n := by
  have h := sqprobe_first hH k n
  refine (ξ.isometry (sqprobe_pred hH k n)
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h)).trans ?_
  refine le_trans (lintegral_mono fun ω => lintegral_mono fun a => ?_) h
  exact ENNReal.rpow_le_self_of_le_one
    ((ξ.sqprobe_norm _ _ _ _ _).trans_le (sampled_le_one _ _ _)) (by norm_num)

private theorem sqprobe_lower (hH : ξ.Predictable H) {ω : Ω}
    (hi : (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) = ∞)
    {n : ℕ} (hn : 0 < n) (hs : (∫⁻ a, sampled H ω a ∂ξ.N ω) ≤ n) :
    (n : ℝ≥0∞) ^ (2:ℕ) ≤ liminf
      (fun k => ‖ξ.centered (ξ.sqprobe H k (2*n)) ω‖ₑ ^ (2:ℝ)) atTop := by
  refine le_liminf_of_le (h := ?_)
  filter_upwards [sqprobe_fills hH hi (show 0 < 2*n by omega)] with k hk
  let X := ξ.sqprobe H k (2*n)
  have hx : (∫ a, X ω a ∂ξ.intensity) = 2 * (n:ℝ) := by
    have hpos : 0 ≤ᵐ[ξ.intensity] X ω := ae_of_all _ fun _ => ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hpos
      ((sqprobe_pred hH k (2*n)).path ω).aestronglyMeasurable]
    have he : (fun a => ENNReal.ofReal (X ω a)) = fun a => ‖X ω a‖ₑ :=
      funext fun _ => (Real.eNorm_eq_ofReal ENNReal.toReal_nonneg).symm
    rw [he, hk, ENNReal.toReal_natCast]
    push_cast
    rfl
  have hs' : ‖∫ a, X ω a ∂ξ.N ω‖ₑ ≤ n :=
    (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono (ξ.sqprobe_le H k (2*n) ω)).trans hs)
  have hy := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hs'
  rw [ENNReal.toReal_natCast, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hy
  have hb : (n:ℝ) ≤ |ξ.centered X ω| := by
    rw [centered, hx]
    have h' := (le_abs_self _).trans hy
    exact (show (n:ℝ) ≤ -((∫ a, X ω a ∂ξ.N ω) - 2*(n:ℝ)) by linarith).trans
      (neg_le_abs _)
  rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ zero_le
    (by simpa using (ENNReal.ofReal_le_ofReal hb)) _

/-- On the event of infinite intensity with sample bounded by m, the
probability times n² is bounded by 2n for every n at least m. -/
private theorem sqprobe_null (hH : ξ.Predictable H) (m : ℕ) :
    P {ω | (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) = ∞ ∧
      (∫⁻ a, sampled H ω a ∂ξ.N ω) ≤ m} = 0 := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  let E := {ω | (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) = ∞ ∧
    (∫⁻ a, sampled H ω a ∂ξ.N ω) ≤ m}
  have hE : NullMeasurableSet E P := by
    have hm : ξ.MarkedPredictable (sampled H) :=
      hH.marked (g := fun z => (min 1 ‖z.1*z.2‖ₑ) ^ (2:ℝ)) (by fun_prop)
    have hi : Measurable (fun ω => ∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) :=
      ((measurable_scaledMoment ξ.ν 2).comp hH.measurable).lintegral_prod_left'
    exact (measurableSet_eq_fun hi measurable_const).nullMeasurableSet.inter
      (nullMeasurableSet_le hm.aemeasurable aemeasurable_const)
  change P E = 0
  by_contra he
  have hp := ENNReal.toReal_pos he (measure_ne_top _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (m:ℝ) (2 / (P E).toReal))
  have hn' : m < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hn'' : 0 < n := by omega
  let U := fun k ω => ‖ξ.centered (ξ.sqprobe H k (2*n)) ω‖ₑ ^ (2:ℝ)
  have hm (k : ℕ) : AEMeasurable (U k) (P.restrict E) :=
    ((ξ.centered_aemeasurable (sqprobe_pred hH k (2*n))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (sqprobe_first hH k (2*n)))).eNorm.pow_const
        (2:ℝ)).restrict
  have hbound : (n:ℝ≥0∞) ^ (2:ℕ) * P E ≤ ((2*n : ℕ):ℝ≥0∞) := by
    calc
      _ = ∫⁻ _ in E, (n:ℝ≥0∞) ^ (2:ℕ) ∂P := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in E, liminf (fun k => U k ω) atTop ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem₀ hE] with ω hω using
          sqprobe_lower hH hω.1 hn'' (hω.2.trans (Nat.cast_le.mpr hn'.le))
      _ ≤ liminf (fun k => ∫⁻ ω in E, U k ω ∂P) atTop := lintegral_liminf_le' hm
      _ ≤ liminf (fun _ : ℕ => ((2*n : ℕ):ℝ≥0∞)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k =>
          (setLIntegral_le_lintegral E (U k)).trans (sqprobe_second hH k (2*n)))
      _ = _ := liminf_const _
  have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  push_cast at hreal
  have hlarge := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hn)
  nlinarith [mul_lt_mul_of_pos_left hlarge (show (0:ℝ) < n by exact_mod_cast hn'')]

/-- Finite observed truncated squared jumps imply finiteness of the
integrated truncated second moment almost surely. -/
theorem intensity_finite_of_sample (hH : ξ.Predictable H)
    (hs : ∀ᵐ ω ∂P, (∫⁻ a, sampled H ω a ∂ξ.N ω) ≠ ∞) :
    ∀ᵐ ω ∂P, (∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) ≠ ∞ := by
  have h : ∀ m : ℕ, ∀ᵐ ω ∂P, ¬ ((∫⁻ y, scaledMoment ξ.ν 2 (H (y,ω)) ∂base d) = ∞ ∧
      (∫⁻ a, sampled H ω a ∂ξ.N ω) ≤ m) := by
    intro m
    rw [ae_iff]
    simp only [not_not]
    exact sqprobe_null hH m
  filter_upwards [hs, ae_all_iff.mpr h] with ω hω hw
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hω
  exact fun hi => hw m ⟨hi, hm.le⟩

end Noise

end LevyIntegration
