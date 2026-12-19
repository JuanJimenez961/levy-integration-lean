module

public import LevyIntegration.NullTransfer

@[expose] public section

/-!
# Compensation for nonnegative predictable integrands

On finite windows the result for indicators extends by addition and monotone
convergence. An increasing sequence of windows covers all positive times.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal

namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- Predictable in time and outcome, Borel in space and the jump mark.
Only the restriction to nonnegative times enters this definition. -/
def MarkedPredictable (Z : Noise d P) (f : Ω → ST d × ℝ → ℝ≥0∞) : Prop :=
  Measurable[(Z.F.predictable.prod (borel (Space d))).prod (borel ℝ)]
    (fun q : ((ℝ≥0 × Ω) × Space d) × ℝ =>
      f q.1.1.2 (((q.1.1.1 : ℝ), q.1.2), q.2))

/-- A measurable test of a predictable field and a jump mark. -/
theorem Predictable.marked {Z : Noise d P} {u : Field d Ω} (hu : Z.Predictable u)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Z.MarkedPredictable (fun ω a => g (u (a.1,ω), a.2)) := by
  unfold MarkedPredictable
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  exact hg.comp ((hu.predictable.comp measurable_fst).prodMk measurable_snd)

private theorem mark_measurable (Z : Noise d P) :
    @Measurable (Ω × (ST d × ℝ)) ℝ (generateFrom Z.rectangles) (borel ℝ)
      (fun z => z.2.2) := by
  intro B hB
  apply measurableSet_generateFrom
  refine ⟨0,univ,{z | z.2 ∈ B},MeasurableSet.univ,?_,fun _ _ h => h,?_⟩
  · rw [← BorelSpace.measurable_eq] at hB
    exact hB.preimage measurable_snd
  · ext q
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

private theorem integral_window (Z : Noise d P)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hfin : Z.intensity W ≠ ∞)
    {f : Ω × (ST d × ℝ) → ℝ≥0∞} (hf : Measurable[generateFrom Z.rectangles] f) :
    AEMeasurable (fun ω => ∫⁻ a in W, f (ω,a) ∂Z.N ω) P ∧
      (∫⁻ ω, ∫⁻ a in W, f (ω,a) ∂Z.N ω ∂P) =
        ∫⁻ q, f q ∂P.prod (Z.intensity.restrict W) := by
  refine @Measurable.ennreal_induction _ (generateFrom Z.rectangles)
    (fun f => AEMeasurable (fun ω => ∫⁻ a in W, f (ω,a) ∂Z.N ω) P ∧
      (∫⁻ ω, ∫⁻ a in W, f (ω,a) ∂Z.N ω ∂P) =
        ∫⁻ q, f q ∂P.prod (Z.intensity.restrict W)) ?_ ?_ ?_ f hf
  · intro c E hE
    have hE' := Z.rectangles_le _ hE
    obtain ⟨hm,he⟩ := Z.on_window hW hpos hfin hE
    have heq (ω : Ω) : (∫⁻ a in W, E.indicator (fun _ => c) (ω,a) ∂Z.N ω) =
        c * Z.countIn W E ω := by
      simp only [← indicator_comp_right]
      exact lintegral_indicator_const (hE'.preimage measurable_prodMk_left) c
    simp_rw [heq]
    refine ⟨hm.const_mul c, ?_⟩
    rw [lintegral_const_mul'' c hm, he, lintegral_indicator_const hE']
  · intro f g _ hf _ ihf ihg
    have hf' := hf.mono Z.rectangles_le le_rfl
    have heq (ω : Ω) : (∫⁻ a in W, (f + g) (ω,a) ∂Z.N ω) =
        (∫⁻ a in W, f (ω,a) ∂Z.N ω) + ∫⁻ a in W, g (ω,a) ∂Z.N ω :=
      lintegral_add_left (hf'.comp measurable_prodMk_left) _
    simp_rw [heq]
    refine ⟨ihf.1.add ihg.1, ?_⟩
    simp only [Pi.add_apply]
    rw [lintegral_add_left' ihf.1, ihf.2, ihg.2, lintegral_add_left hf']
  · intro f hf hmono ih
    have hf' : ∀ n, Measurable (f n) := fun n => (hf n).mono Z.rectangles_le le_rfl
    have heq (ω : Ω) : (∫⁻ a in W, ⨆ n, f n (ω,a) ∂Z.N ω) =
        ⨆ n, ∫⁻ a in W, f n (ω,a) ∂Z.N ω :=
      lintegral_iSup (fun n => (hf' n).comp measurable_prodMk_left)
        (fun _ _ hij a => hmono hij (ω,a))
    simp_rw [heq]
    refine ⟨AEMeasurable.iSup (fun n => (ih n).1), ?_⟩
    rw [lintegral_iSup' (fun n => (ih n).1)
      (ae_of_all _ fun ω _ _ hij => lintegral_mono fun a => hmono hij (ω,a)),
      lintegral_iSup hf' hmono]
    exact iSup_congr fun n => (ih n).2
private theorem marked_window (Z : Noise d P)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hfin : Z.intensity W ≠ ∞)
    {f : Ω → ST d × ℝ → ℝ≥0∞} (hf : Z.MarkedPredictable f) :
    AEMeasurable (fun ω => ∫⁻ a in W, f ω a ∂Z.N ω) P ∧
      Measurable (fun ω => ∫⁻ a in W, f ω a ∂Z.intensity) ∧
      (∫⁻ ω, ∫⁻ a in W, f ω a ∂Z.N ω ∂P) = ∫⁻ ω, ∫⁻ a in W, f ω a ∂Z.intensity ∂P := by
  let g := fun q : Ω × (ST d × ℝ) =>
    f q.1 (((q.2.1.1.toNNReal : ℝ), q.2.1.2), q.2.2)
  have hg : Measurable[generateFrom Z.rectangles] g := by
    unfold MarkedPredictable at hf
    exact hf.comp ((Z.time_measurable.prodMk Z.spatial_measurable).prodMk Z.mark_measurable)
  have hg' := hg.mono Z.rectangles_le le_rfl
  obtain ⟨hm,he⟩ := Z.integral_window hW hpos hfin hg
  have heq (ω : Ω) (μ : Measure (ST d × ℝ)) :
      (∫⁻ a in W, f ω a ∂μ) = ∫⁻ a in W, g (ω,a) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hW] with a ha
    simp only [g, Real.coe_toNNReal _ (hpos a ha).le, Prod.mk.eta]
  simp_rw [heq]
  exact ⟨hm,hg'.lintegral_prod_right',he.trans (lintegral_prod _ hg'.aemeasurable)⟩

private theorem compensate (Z : Noise d P)
    {f : Ω → ST d × ℝ → ℝ≥0∞} (hf : Z.MarkedPredictable f) :
    AEMeasurable (fun ω => ∫⁻ a, f ω a ∂Z.N ω) P ∧
      Measurable (fun ω => ∫⁻ a, f ω a ∂Z.intensity) ∧
      (∫⁻ ω, ∫⁻ a, f ω a ∂Z.N ω ∂P) = ∫⁻ ω, ∫⁻ a, f ω a ∂Z.intensity ∂P := by
  let D := {a : ST d × ℝ | 0 < a.1.1}
  let W := fun n => spanningSets Z.intensity n ∩ D
  have hmono : Monotone W :=
    fun _ _ hij _ ha => ⟨spanningSets_mono hij ha.1, ha.2⟩
  have hall : (⋃ n, W n) = D := by
    simp only [W, ← iUnion_inter, iUnion_spanningSets, univ_inter]
  have hW : ∀ n, MeasurableSet (W n) := fun n =>
    (measurableSet_spanningSets Z.intensity n).inter (measurableSet_lt measurable_const (by fun_prop))
  have hwin := fun n => Z.marked_window (hW n) (fun _ hz => hz.2)
    (ne_top_of_le_ne_top (measure_spanningSets_lt_top Z.intensity n).ne
      (measure_mono inter_subset_left)) hf
  have hlim (ω : Ω) (μ : Measure (ST d × ℝ)) (hp : ∀ᵐ a ∂μ, a ∈ D) :
      (∫⁻ a, f ω a ∂μ) = ⨆ n, ∫⁻ a in W n, f ω a ∂μ := by
    have he := setLIntegral_iUnion_of_directed (μ := μ) (f ω) hmono.directed_le
    rwa [hall, Measure.restrict_eq_self_of_ae_mem hp] at he
  have hN : (fun ω => ∫⁻ a, f ω a ∂Z.N ω) =ᵐ[P]
      (fun ω => ⨆ n, ∫⁻ a in W n, f ω a ∂Z.N ω) := by
    filter_upwards [Z.positiveTimes] with ω hω
    apply hlim
    rw [ae_iff]
    simpa only [D, mem_ofPred_eq, not_lt] using hω
  have hp : ∀ᵐ a ∂Z.intensity, a ∈ D :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  have hI := fun ω => hlim ω Z.intensity hp
  simp_rw [hI]
  refine ⟨(AEMeasurable.iSup (fun n => (hwin n).1)).congr hN.symm,
    Measurable.iSup (fun n => (hwin n).2.1), ?_⟩
  rw [lintegral_congr_ae hN,
    lintegral_iSup' (fun n => (hwin n).1)
      (ae_of_all _ fun _ _ _ hij => lintegral_mono_set (hmono hij)),
    lintegral_iSup (fun n => (hwin n).2.1) (fun _ _ hij _ => lintegral_mono_set (hmono hij))]
  exact iSup_congr fun n => (hwin n).2.2

/-- The random integral is measurable up to a P-null set. -/
theorem MarkedPredictable.aemeasurable {Z : Noise d P}
    {f : Ω → ST d × ℝ → ℝ≥0∞} (hf : Z.MarkedPredictable f) :
    AEMeasurable (fun ω => ∫⁻ a, f ω a ∂Z.N ω) P :=
  (Z.compensate hf).1

/-- The integral against the deterministic intensity is measurable. -/
theorem MarkedPredictable.measurable_intensity {Z : Noise d P}
    {f : Ω → ST d × ℝ → ℝ≥0∞} (hf : Z.MarkedPredictable f) :
    Measurable (fun ω => ∫⁻ a, f ω a ∂Z.intensity) :=
  (Z.compensate hf).2.1

/-- The compensation identity for a nonnegative predictable integrand.
Both sides can be infinite. -/
theorem compensation (Z : Noise d P)
    {f : Ω → ST d × ℝ → ℝ≥0∞} (hf : Z.MarkedPredictable f) :
    (∫⁻ ω, ∫⁻ a, f ω a ∂Z.N ω ∂P) = ∫⁻ ω, ∫⁻ a, f ω a ∂Z.intensity ∂P :=
  (Z.compensate hf).2.2

end LevyIntegration.Noise
