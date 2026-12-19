module

public import LevyIntegration.Noise

@[expose] public section

/-!
# Equality at the atoms of a general Poisson noise

We use the conditional first moment on finite future windows. A π-system
argument extends it to predictable sets, including the set where two
predictable fields disagree. No compensator axiom is required.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal

namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- Events known at s, paired with future points. Negative times do not
contribute to any of the windows in the compensation argument. -/
def rectangles (Z : Noise d P) : Set (Set (Ω × (ST d × ℝ))) :=
  {E | ∃ (s : ℝ≥0) (A : Set Ω) (B : Set (ST d × ℝ)), MeasurableSet[Z.F s] A ∧
    MeasurableSet B ∧ (∀ z ∈ B, 0 < z.1.1 → (s : ℝ) < z.1.1) ∧ E = A ×ˢ B}

theorem rectangles_inter (Z : Noise d P) : IsPiSystem Z.rectangles := by
  rintro _ ⟨s,A,B,hA,hB,hs,rfl⟩ _ ⟨t,C,D,hC,hD,ht,rfl⟩ _
  refine ⟨max s t, A ∩ C, B ∩ D,
    (Z.F.mono (le_max_left s t) _ hA).inter (Z.F.mono (le_max_right s t) _ hC),
    hB.inter hD, ?_, Set.prod_inter_prod⟩
  intro z hz hz'
  exact max_lt (hs z hz.1 hz') (ht z hz.2 hz')

theorem rectangles_le (Z : Noise d P) :
    generateFrom Z.rectangles ≤ (inferInstance : MeasurableSpace (Ω × (ST d × ℝ))) := by
  apply generateFrom_le
  rintro _ ⟨s,A,B,hA,hB,_,rfl⟩
  exact (Z.F.le s _ hA).prod hB

theorem time_measurable (Z : Noise d P) :
    @Measurable (Ω × (ST d × ℝ)) (ℝ≥0 × Ω) (generateFrom Z.rectangles) Z.F.predictable
      (fun z => (z.2.1.1.toNNReal, z.1)) := by
  rw [measurable_iff_comap_le]
  apply comap_le_iff_le_map.mpr
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    apply measurableSet_generateFrom
    refine ⟨0,A,{z | z.1.1 ≤ 0},hA,measurableSet_le (by fun_prop) measurable_const,
      fun _ _ h => h, ?_⟩
    ext q
    change (q.2.1.1.toNNReal = 0 ∧ q.1 ∈ A) ↔ q.1 ∈ A ∧ q.2.1.1 ≤ 0
    rw [Real.toNNReal_eq_zero, and_comm]
  · intro s A hA
    apply measurableSet_generateFrom
    refine ⟨s,A,{z | (s : ℝ) < z.1.1},hA,measurableSet_lt measurable_const (by fun_prop),
      fun _ h _ => h, ?_⟩
    ext q
    change (s < q.2.1.1.toNNReal ∧ q.1 ∈ A) ↔ q.1 ∈ A ∧ (s : ℝ) < q.2.1.1
    rw [Real.lt_toNNReal_iff_coe_lt, and_comm]

theorem spatial_measurable (Z : Noise d P) :
    @Measurable (Ω × (ST d × ℝ)) (Space d) (generateFrom Z.rectangles) (borel (Space d))
      (fun z => z.2.1.2) := by
  intro B hB
  apply measurableSet_generateFrom
  refine ⟨0,univ,{z | z.1.2 ∈ B},MeasurableSet.univ,?_,fun _ _ h => h,?_⟩
  · rw [← BorelSpace.measurable_eq] at hB
    exact hB.preimage (measurable_snd.comp measurable_fst)
  · ext q
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

private def onPoints (u : Field d Ω) (q : Ω × (ST d × ℝ)) : ℝ :=
  u (((q.2.1.1.toNNReal : ℝ), q.2.1.2), q.1)

private theorem predictable_measurable (Z : Noise d P) {u : Field d Ω} (hu : Z.Predictable u) :
    Measurable[generateFrom Z.rectangles] (onPoints u) :=
  hu.predictable.comp (Z.time_measurable.prodMk Z.spatial_measurable)

noncomputable def countIn (Z : Noise d P) (W : Set (ST d × ℝ))
    (E : Set (Ω × (ST d × ℝ))) (ω : Ω) : ℝ≥0∞ :=
  ((Z.N ω).restrict W) (Prod.mk ω ⁻¹' E)

/-- The compensator formula on a fixed finite window. -/
theorem on_window (Z : Noise d P)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hfin : Z.intensity W ≠ ∞)
    {E : Set (Ω × (ST d × ℝ))} (hE : MeasurableSet[generateFrom Z.rectangles] E) :
    AEMeasurable (Z.countIn W E) P ∧ (∫⁻ ω, Z.countIn W E ω ∂P) =
      P.prod (Z.intensity.restrict W) E := by
  let _ := Z.isProbability
  let Q := P.prod (Z.intensity.restrict W)
  have hQ : Q univ = Z.intensity W := by
    unfold Q
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, one_mul]
  have hmW : Measurable (fun ω => Z.N ω W) := (Measure.measurable_coe hW).comp Z.measurable
  have hiW : (∫⁻ ω, Z.N ω W ∂P) = Z.intensity W := by
    simpa using Z.mean_count 0 (A := univ) MeasurableSet.univ hW hpos hfin
  induction E, hE using MeasurableSpace.induction_on_inter
      (m := generateFrom Z.rectangles) rfl Z.rectangles_inter with
  | empty =>
    have he : Z.countIn W ∅ = 0 := by ext; simp [countIn]
    rw [he]
    exact ⟨measurable_const.aemeasurable, by simp⟩
  | basic t ht =>
    obtain ⟨s,A,B,hA,hB,hs,rfl⟩ := ht
    have hA' := Z.F.le s _ hA
    have he : Z.countIn W (A ×ˢ B) =
        A.indicator (fun ω => Z.N ω (B ∩ W)) := by
      funext ω
      by_cases h : ω ∈ A
      · have hE : Prod.mk ω ⁻¹' (A ×ˢ B) = B := by ext; simp [h]
        rw [countIn,hE,Measure.restrict_apply hB,Set.indicator_of_mem h]
      · have hE : Prod.mk ω ⁻¹' (A ×ˢ B) = ∅ := by ext; simp [h]
        rw [countIn,hE,measure_empty,Set.indicator_of_notMem h]
    rw [he]
    refine ⟨(((Measure.measurable_coe (hB.inter hW)).comp Z.measurable).indicator hA').aemeasurable, ?_⟩
    rw [lintegral_indicator hA', Measure.prod_prod, Measure.restrict_apply hB]
    exact Z.mean_count s hA (hB.inter hW) (fun z hz => hs z hz.1 (hpos z hz.2))
      (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))
  | compl t ht ih =>
    have ht' := Z.rectangles_le _ ht
    have hQfin : Q t ≠ ∞ := ne_top_of_le_ne_top (hQ.trans_ne hfin)
      (measure_mono (subset_univ _))
    have hle : Z.countIn W t ≤ᵐ[P] fun ω => Z.N ω W := by
      filter_upwards with ω
      unfold countIn
      rw [Measure.restrict_apply' hW]
      exact measure_mono inter_subset_right
    have he : Z.countIn W tᶜ =ᵐ[P] ((fun ω => Z.N ω W) - Z.countIn W t) := by
      filter_upwards [ae_lt_top hmW (hiW.trans_ne hfin), hle] with ω hω hle'
      have hlt : Z.countIn W t ω ≠ ∞ := (hle'.trans_lt hω).ne
      unfold countIn at *
      rw [Set.preimage_compl, measure_compl (ht'.preimage measurable_prodMk_left) hlt,
        Measure.restrict_apply_univ, Pi.sub_apply]
    refine ⟨(hmW.aemeasurable.sub ih.1).congr he.symm, ?_⟩
    rw [lintegral_congr_ae he, measure_compl ht' hQfin]
    simp only [Pi.sub_apply]
    rw [lintegral_sub' ih.1 (ih.2.trans_ne hQfin) hle, hiW, ih.2, hQ]
  | iUnion f hfd hfm ih =>
    have he : Z.countIn W (⋃ i, f i) = fun ω => ∑' i, Z.countIn W (f i) ω := by
      funext ω
      unfold countIn
      rw [Set.preimage_iUnion]
      exact measure_iUnion (fun i j hij => Disjoint.preimage _ (hfd hij))
        (fun i => (Z.rectangles_le _ (hfm i)).preimage measurable_prodMk_left)
    rw [he]
    refine ⟨AEMeasurable.tsum (fun i => (ih i).1), ?_⟩
    rw [lintegral_tsum (fun i => (ih i).1), measure_iUnion hfd (fun i => Z.rectangles_le _ (hfm i))]
    exact tsum_congr fun i => (ih i).2

/-- Equality under the deterministic intensity holds on every finite window. -/
private lemma window_null (Z : Noise d P) (u v : Field d Ω)
    (hu : Z.Predictable u) (hv : Z.Predictable v)
    (he : u =ᵐ[(base d).prod P] v)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hfin : Z.intensity W ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂(Z.N ω).restrict W, u (a.1,ω) = v (a.1,ω) := by
  let _ := Z.isProbability
  let _ := Z.sigmaFinite
  let E := {q | onPoints u q ≠ onPoints v q}
  have hE : MeasurableSet[generateFrom Z.rectangles] E :=
    (measurableSet_eq_fun (Z.predictable_measurable hu) (Z.predictable_measurable hv)).compl
  obtain ⟨hm, h⟩ := Z.on_window hW hpos hfin hE
  have hswap : ∀ᵐ ω ∂P, ∀ᵐ x ∂base d, u (x,ω) = v (x,ω) :=
    (Measure.ae_ae_comm (p := fun x ω => u (x,ω) = v (x,ω))
      (measurableSet_eq_fun hu.measurable hv.measurable)).mp
        (Measure.ae_ae_of_ae_prod he)
  have hz : P.prod (Z.intensity.restrict W) E = 0 := by
    rw [Measure.prod_apply (Z.rectangles_le _ hE)]
    refine (lintegral_congr_ae (g := 0) ?_).trans (by simp)
    filter_upwards [hswap] with ω hω
    have ha : ∀ᵐ a ∂Z.intensity, u (a.1,ω) = v (a.1,ω) := by
      unfold intensity
      refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
      · exact measurableSet_eq_fun (hu.measurable.comp
          (measurable_fst.prodMk measurable_const)) (hv.measurable.comp
          (measurable_fst.prodMk measurable_const))
      exact hω.mono fun x hx => ae_of_all _ fun _ => hx
    have hs : ∀ᵐ a ∂Z.intensity.restrict W, onPoints u (ω,a) = onPoints v (ω,a) := by
      filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hW] with a h1 h2
      simpa only [onPoints, Real.coe_toNNReal _ (hpos a h2).le, Prod.mk.eta] using h1
    exact ae_iff.mp hs
  have hzero := (lintegral_eq_zero_iff' hm).mp (h.trans hz)
  filter_upwards [hzero] with ω hω
  have ha : ∀ᵐ a ∂(Z.N ω).restrict W, onPoints u (ω,a) = onPoints v (ω,a) :=
    ae_iff.mpr hω
  filter_upwards [ha, ae_restrict_mem hW] with a h1 h2
  simpa only [onPoints, Real.coe_toNNReal _ (hpos a h2).le, Prod.mk.eta] using h1

/-- Predictability transfers equality almost everywhere for space-time times P
to equality at all Poisson points almost surely. -/
theorem null_transfer (Z : Noise d P) (u v : Field d Ω)
    (hu : Z.Predictable u) (hv : Z.Predictable v)
    (he : u =ᵐ[(base d).prod P] v) :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂Z.N ω, u (a.1,ω) = v (a.1,ω) := by
  let W := fun n => spanningSets Z.intensity n ∩ {z | 0 < z.1.1}
  have hW : ∀ n, MeasurableSet (W n) := fun n =>
    (measurableSet_spanningSets Z.intensity n).inter (measurableSet_lt measurable_const (by fun_prop))
  have hw : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ a ∂(Z.N ω).restrict (W n), u (a.1,ω) = v (a.1,ω) :=
    fun n => Z.window_null u v hu hv he (hW n) (fun _ hz => hz.2)
      (ne_top_of_le_ne_top (measure_spanningSets_lt_top Z.intensity n).ne
        (measure_mono inter_subset_left))
  filter_upwards [Z.positiveTimes, ae_all_iff.mpr hw] with ω hω h
  have hp : ∀ᵐ a ∂Z.N ω, 0 < a.1.1 := by
    rw [ae_iff]
    simpa only [not_lt] using hω
  have hall := ae_all_iff.mpr (fun n => (ae_restrict_iff' (hW n)).mp (h n))
  filter_upwards [hp,hall] with a ha h'
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (show a ∈ ⋃ n, spanningSets Z.intensity n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact h' n ⟨hn,ha⟩

end LevyIntegration.Noise
