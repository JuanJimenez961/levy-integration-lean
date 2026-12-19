module

public import LevyIntegration.Stopping
public import LevyIntegration.Predictable
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Predictability of the characteristic cutoff

The accumulated mass at time t is the supremum over earlier rational
times. On paths of finite total mass it is also the infimum over later
rational times, since a fixed time slice has zero Lebesgue measure.
Completeness of the filtration accounts for the exceptional paths.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal

noncomputable section
namespace LevyIntegration
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω}

def throughLevel (A : ST d × Ω → ℝ≥0∞) (n : ℕ) : Set (ST d × Ω) :=
  {z | past A z.1.1 z.2 < n}

omit [MeasurableSpace Ω] in
theorem past_eq_iSup (A : ST d × Ω → ℝ≥0∞) (t : ℝ) (ω : Ω) :
    past A t ω = ⨆ r : ℚ, if (r : ℝ) < t then past A r ω else 0 := by
  let I := {r : ℚ // (r : ℝ) < t}
  let E : I → Set (ST d) := fun r => {y | y.1 < (r.val : ℝ)}
  have he : {y : ST d | y.1 < t} = ⋃ i, E i := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, E]
    constructor
    · intro hy
      obtain ⟨r, hyr, hrt⟩ := exists_rat_btwn hy
      exact ⟨⟨r,hrt⟩, hyr⟩
    · rintro ⟨i,hi⟩
      exact hi.trans i.property
  have hd : Directed (· ⊆ ·) E := by
    intro i j
    rcases le_total (i.val : ℝ) (j.val : ℝ) with h|h
    · exact ⟨j, fun _ hy => lt_of_lt_of_le hy h, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, fun _ hy => lt_of_lt_of_le hy h⟩
  apply le_antisymm
  · unfold past window
    rw [he, setLIntegral_iUnion_of_directed _ hd]
    refine iSup_le fun i => le_iSup_of_le i.val ?_
    rw [ite_eq_left i.property]
  · apply iSup_le
    intro r
    split
    · next hr => exact lintegral_mono_set fun _ hy => lt_trans hy hr
    · exact bot_le

theorem measurable_throughLevel {A : ST d × Ω → ℝ≥0∞} (hA : Measurable A) (n : ℕ) :
    MeasurableSet (throughLevel A n) := by
  refine measurableSet_lt (f := fun z : ST d × Ω => past A z.1.1 z.2) ?_ measurable_const
  rw [show (fun z : ST d × Ω => past A z.1.1 z.2) =
    (fun z => ⨆ r : ℚ, if (r:ℝ) < z.1.1 then past A r z.2 else 0) from
      funext fun _ => past_eq_iSup _ _ _]
  refine Measurable.iSup fun r => Measurable.ite ?_
    ((measurable_past hA r).comp measurable_snd) measurable_const
  exact measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)

omit [MeasurableSpace Ω] in
theorem past_eq_iInf {A : ST d × Ω → ℝ≥0∞} {ω : Ω}
    (hfin : (∫⁻ y, A (y,ω) ∂base d) ≠ ∞) (t : ℝ) :
    past A t ω = ⨅ r : {q : ℚ // t < (q : ℝ)}, past A r.val ω := by
  let I := {q : ℚ // t < (q : ℝ)}
  let E : I → Set (ST d) := fun r => {y | y.1 < (r.val : ℝ)}
  let μ := (base d).withDensity fun y => A (y,ω)
  have hm : Monotone E := by
    intro i j hij y hy
    exact lt_of_lt_of_le (show y.1 < (i.val : ℝ) from hy) (Rat.cast_le.mpr hij)
  have hE (i : I) : MeasurableSet (E i) :=
    measurableSet_lt measurable_fst measurable_const
  have he (i : I) : μ (E i) = past A i.val ω := withDensity_apply _ (hE i)
  have hf : ∃ i, μ (E i) ≠ ∞ := by
    obtain ⟨r,hr⟩ := exists_rat_gt t
    refine ⟨⟨r,hr⟩, ?_⟩
    rw [he]
    exact ne_top_of_le_ne_top hfin (lintegral_mono' Measure.restrict_le_self le_rfl)
  have htime : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ t := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have ht : {y : ST d | y.1 < t} =ᵐ[base d] ⋂ i, E i := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime] with y hy
    simp only [E, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun h i => h.trans i.property
    · intro h
      by_contra! h'
      obtain ⟨q,hq,hqy⟩ := exists_rat_btwn (lt_of_le_of_ne h' (Ne.symm hy))
      exact (h ⟨q,hq⟩).not_ge hqy.le
  calc
    past A t ω = μ (⋂ i, E i) := by
      unfold μ past window
      rw [withDensity_apply _ (MeasurableSet.iInter hE), Measure.restrict_congr_set ht]
    _ = ⨅ i, μ (E i) := hm.measure_iInter (fun i => (hE i).nullMeasurableSet) hf
    _ = _ := iInf_congr he

omit [MeasurableSpace Ω] in
theorem throughLevel_iff_beforeLevel {A : ST d × Ω → ℝ≥0∞} {ω : Ω}
    (hfin : (∫⁻ y, A (y,ω) ∂base d) ≠ ∞) (n : ℕ) (y : ST d) :
    (y,ω) ∈ throughLevel A n ↔ (y,ω) ∈ beforeLevel A n := by
  change past A y.1 ω < n ↔ ∃ r : ℚ, y.1 < r ∧ past A r ω < n
  rw [past_eq_iInf hfin, iInf_lt_iff]
  exact ⟨fun ⟨r,h⟩ => ⟨r.val,r.property,h⟩, fun ⟨r,hr,h⟩ => ⟨⟨r,hr⟩,h⟩⟩

/-- The integral on (0,s) is known at time s. Use the trace of the
predictable σ-algebra on [0,s], and clamp times to that interval. -/
theorem Noise.Predictable.measurable_past (hH : ξ.Predictable H) (s : ℝ≥0) :
    Measurable[ξ.F s] (past (ξ.characteristic ∘ H) s) := by
  let c : ℝ → Iic s := fun t => ⟨min t.toNNReal s, min_le_right t.toNNReal s⟩
  have mc : Measurable c := by
    exact ((show Measurable (fun t : ℝ => t.toNNReal) by fun_prop).min
      measurable_const).subtype_mk
  let B : ST d × Ω → ℝ≥0∞ := fun z =>
    ξ.characteristic (H ((((c z.1.1).val : ℝ),z.1.2), z.2))
  have mb : Measurable[(inferInstance : MeasurableSpace (ST d)).prod (ξ.F s)] B := by
    have hp := hH.predictable
    rw [← BorelSpace.measurable_eq] at hp
    have mchar := ξ.measurable_characteristic
    have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := s)
    let : MeasurableSpace Ω := ξ.F s
    exact mchar.comp (hp.comp
      ((mi.comp
        ((mc.comp measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.snd))
  have he : past (ξ.characteristic ∘ H) s =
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

/-- The accumulated characteristic is predictable, even without finiteness. -/
theorem Noise.Predictable.accumulated (hH : ξ.Predictable H) :
    Measurable[ξ.F.predictable] fun z : ℝ≥0 × Ω =>
      past (ξ.characteristic ∘ H) z.1 z.2 := by
  let A := ξ.characteristic ∘ H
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
      (measurableSet_lt measurable_const (hH.measurable_past s))
  · simp only [past, window_eq, Ioo_eq_empty_of_le (le_of_not_ge hr),
      Measure.restrict_empty, Measure.zero_prod, lintegral_zero_measure, ite_self]
    exact measurable_const

private theorem lifted_null_predictable {A : Set Ω} (hA : P A = 0) :
    MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω | z.2 ∈ A} := by
  let _ := ξ.complete
  have hm : MeasurableSet[ξ.F ⊥] A :=
    Filtration.IsComplete.measurableSet_of_null (𝓕 := ξ.F) hA ⊥
  have he : {z : ℝ≥0 × Ω | z.2 ∈ A} = {⊥} ×ˢ A ∪ Ioi ⊥ ×ˢ A := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_singleton_iff, mem_Ioi,
      bot_lt_iff_ne_bot]
    tauto
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod hm).union
    (measurableSet_predictable_Ioi_prod hm)

/-- The countable definition using future rational times is itself
predictable. On paths with infinite mass all the countably many events
needed to describe it belong to the initial σ-algebra. -/
theorem Noise.Predictable.beforeLevel_set (hH : ξ.Predictable H)
    (hfin : ξ.admissible H) (n : ℕ) :
    MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω |
      (((z.1 : ℝ), (0 : Space d)), z.2) ∈ beforeLevel (ξ.characteristic ∘ H) n} := by
  let A := ξ.characteristic ∘ H
  let B := {ω | ¬ (∫⁻ y, A (y,ω) ∂base d) ≠ ∞}
  have hB : P B = 0 := ae_iff.mp hfin
  let E := {z : ℝ≥0 × Ω | z.2 ∈ B}
  let D := {z : ℝ≥0 × Ω | past A z.1 z.2 < n}
  let Q (r : ℚ) := {z : ℝ≥0 × Ω | (z.1 : ℝ) < r ∧ z.2 ∈ B ∧ past A r z.2 < n}
  have hE : MeasurableSet[ξ.F.predictable] E := lifted_null_predictable hB
  have hD : MeasurableSet[ξ.F.predictable] D :=
    measurableSet_lt hH.accumulated measurable_const
  have hQ (r : ℚ) : MeasurableSet[ξ.F.predictable] (Q r) := by
    have hN : P {ω | ω ∈ B ∧ past A r ω < n} = 0 :=
      measure_mono_null (fun _ h => h.1) hB
    exact (measurableSet_lt (measurable_coe_nnreal_real.comp ξ.predictable_time)
      (measurable_const (a := (r:ℝ)))).inter (lifted_null_predictable (ξ := ξ) hN)
  have he : {z : ℝ≥0 × Ω | (((z.1 : ℝ), (0 : Space d)), z.2) ∈ beforeLevel A n} =
      (D \ E) ∪ ⋃ r, Q r := by
    ext z
    by_cases hb : z.2 ∈ B
    · simp [D,E,Q,beforeLevel,hb]
    · have hf : (∫⁻ y, A (y,z.2) ∂base d) ≠ ∞ := not_not.mp hb
      simp only [D,E,Q,mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_iUnion,hb,
        not_false_eq_true,and_true,false_and,and_false,exists_false,or_false]
      exact (throughLevel_iff_beforeLevel hf n ((z.1:ℝ), (0 : Space d))).symm
  rw [he]
  exact (hD.diff hE).union (MeasurableSet.iUnion hQ)

theorem Noise.Predictable.throughLevel (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (n : ℕ) :
    ξ.Predictable ((LevyIntegration.throughLevel (ξ.characteristic ∘ H) n).indicator G) := by
  refine ⟨hG.measurable.indicator (measurable_throughLevel
    (ξ.measurable_characteristic.comp hH.measurable) n), ?_⟩
  have hm := measurableSet_lt hH.accumulated (measurable_const (a := (n : ℝ≥0∞)))
  exact hG.predictable.indicator (hm.preimage measurable_fst)

theorem Noise.Predictable.beforeLevel (hH : ξ.Predictable H) (hG : ξ.Predictable G)
    (hfin : ξ.admissible H) (n : ℕ) :
    ξ.Predictable ((LevyIntegration.beforeLevel (ξ.characteristic ∘ H) n).indicator G) := by
  refine ⟨hG.measurable.indicator (measurable_beforeLevel
    (ξ.measurable_characteristic.comp hH.measurable) n), ?_⟩
  exact hG.predictable.indicator ((hH.beforeLevel_set hfin n).preimage measurable_fst)

end LevyIntegration
