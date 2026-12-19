module

public import LevyIntegration.NullTransfer
public import LevyIntegration.LargeMarks
public import LevyIntegration.PoissonCovariance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Isometry for compensated counts of predictable events

On a finite deterministic window, the total count and the intensity
dominate every count and compensator of a predictable event. This gives
a summable bound for disjoint unions. A π-system argument then extends
the covariance of two rectangles, one variable at a time.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace Filter
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {W : Set (ST d × ℝ)} {E F : Set (Ω × (ST d × ℝ))}

/-- The compensated count of a random section in W. -/
def compensatedEvent (ξ : Noise d P) (W : Set (ST d × ℝ))
    (E : Set (Ω × (ST d × ℝ))) (ω : Ω) : ℝ :=
  ((ξ.N ω).restrict W).real (Prod.mk ω ⁻¹' E) -
    (ξ.intensity.restrict W).real (Prod.mk ω ⁻¹' E)

private def eventBound (ξ : Noise d P) (W : Set (ST d × ℝ))
    (E : Set (Ω × (ST d × ℝ))) (ω : Ω) : ℝ :=
  ((ξ.N ω).restrict W).real (Prod.mk ω ⁻¹' E) +
    (ξ.intensity.restrict W).real (Prod.mk ω ⁻¹' E)

private theorem event_pi (ξ : Noise d P) : IsPiSystem ξ.rectangles := by
  rintro _ ⟨s,A,B,hA,hB,hs,rfl⟩ _ ⟨t,C,D,hC,hD,ht,rfl⟩ _
  refine ⟨max s t, A ∩ C, B ∩ D,
    (ξ.F.mono (le_max_left s t) _ hA).inter (ξ.F.mono (le_max_right s t) _ hC),
    hB.inter hD, ?_, Set.prod_inter_prod⟩
  intro z hz hz'
  exact max_lt (hs z hz.1 hz') (ht z hz.2 hz')

private theorem univ_event (ξ : Noise d P) :
    (univ : Set (Ω × (ST d × ℝ))) ∈ ξ.rectangles :=
  ⟨0, univ, univ, MeasurableSet.univ, MeasurableSet.univ,
    fun _ _ h => h, Set.univ_prod_univ.symm⟩

private theorem hasSum_real_disjoint {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hfin : μ univ ≠ ∞) {f : ℕ → Set α} (hd : Pairwise (Function.onFun Disjoint f))
    (hm : ∀ i, MeasurableSet (f i)) :
    HasSum (fun i => μ.real (f i)) (μ.real (⋃ i, f i)) := by
  have hf : (∑' i, μ (f i)) ≠ ∞ := by
    rw [← measure_iUnion hd hm]
    exact ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  have hf' : ∀ i, μ (f i) ≠ ∞ := fun _ =>
    ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
  rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq hf']
  exact (ENNReal.summable_toReal hf).hasSum

private theorem hasSum_real_sections {μ : Measure (ST d × ℝ)} (hf : μ W ≠ ∞)
    {f : ℕ → Set (Ω × (ST d × ℝ))} (hd : Pairwise (Function.onFun Disjoint f))
    (hm : ∀ i, MeasurableSet (f i)) (ω : Ω) :
    HasSum (fun i => (μ.restrict W).real (Prod.mk ω ⁻¹' f i))
      ((μ.restrict W).real (Prod.mk ω ⁻¹' ⋃ i, f i)) := by
  rw [Set.preimage_iUnion]
  exact hasSum_real_disjoint ((Measure.restrict_apply_univ _).trans_ne hf)
    (fun _ _ hij => Disjoint.preimage _ (hd hij))
    (fun i => (hm i).preimage measurable_prodMk_left)

private theorem abs_compensatedEvent_le (ξ : Noise d P) (ω : Ω) :
    |ξ.compensatedEvent W E ω| ≤ ξ.eventBound W E ω := by
  unfold compensatedEvent eventBound
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg measureReal_nonneg])

private theorem eventBound_le (ξ : Noise d P)
    (hf : ξ.intensity W ≠ ∞) {ω : Ω} (hω : ξ.N ω W ≠ ∞) :
    ξ.eventBound W E ω ≤ (ξ.N ω).real W + ξ.intensity.real W := by
  unfold eventBound
  have h {μ : Measure (ST d × ℝ)} (hf' : μ W ≠ ∞) :
      (μ.restrict W).real (Prod.mk ω ⁻¹' E) ≤ μ.real W := by
    have h' := measureReal_mono (μ := μ.restrict W) (subset_univ (Prod.mk ω ⁻¹' E))
      ((Measure.restrict_apply_univ _).trans_ne hf')
    simpa only [measureReal_def, Measure.restrict_apply_univ] using h'
  exact add_le_add (h hω) (h hf)

private theorem memLp_events (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hN : MemLp (fun ω => (ξ.N ω).real W) 2 P)
    (hE : MeasurableSet[generateFrom ξ.rectangles] E) :
    MemLp (ξ.compensatedEvent W E) 2 P ∧ MemLp (ξ.eventBound W E) 2 P := by
  let _ := ξ.isProbability
  have h1 : AEMeasurable (fun ω => ((ξ.N ω).restrict W).real (Prod.mk ω ⁻¹' E)) P :=
    (ξ.on_window hW hp hf hE).1.ennreal_toReal
  have h2 : AEMeasurable (fun ω => (ξ.intensity.restrict W).real (Prod.mk ω ⁻¹' E)) P :=
    (measurable_measure_prodMk_left (ν := ξ.intensity.restrict W)
      (ξ.rectangles_le _ hE)).ennreal_toReal.aemeasurable
  have hb : MemLp (ξ.eventBound W E) 2 P := by
    refine (hN.add (memLp_const (ξ.intensity.real W))).mono'
      (h1.add h2).aestronglyMeasurable ?_
    filter_upwards [ξ.ae_nat_count hW hp hf] with ω hω
    obtain ⟨k, hk⟩ := hω
    have h : 0 ≤ ξ.eventBound W E ω := add_nonneg measureReal_nonneg measureReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact ξ.eventBound_le hf (hk.trans_ne (ENNReal.natCast_ne_top k))
  refine ⟨hb.mono' (h1.sub h2).aestronglyMeasurable ?_, hb⟩
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact ξ.abs_compensatedEvent_le ω

private theorem compensatedEvent_compl (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hE : MeasurableSet E) :
    ξ.compensatedEvent W Eᶜ =ᵐ[P] ξ.compensatedEvent W univ - ξ.compensatedEvent W E := by
  filter_upwards [ξ.ae_nat_count hW hp hf] with ω hω
  obtain ⟨k, hk⟩ := hω
  have hc {μ : Measure (ST d × ℝ)} (h : μ W ≠ ∞) :
      (μ.restrict W).real (Prod.mk ω ⁻¹' Eᶜ) =
      (μ.restrict W).real (Prod.mk ω ⁻¹' univ) - (μ.restrict W).real (Prod.mk ω ⁻¹' E) := by
    let _ : IsFiniteMeasure (μ.restrict W) :=
      ⟨lt_top_iff_ne_top.mpr ((Measure.restrict_apply_univ _).trans_ne h)⟩
    rw [Set.preimage_compl, Set.preimage_univ, measureReal_compl (hE.preimage measurable_prodMk_left)]
  simp only [Pi.sub_apply, compensatedEvent, hc (hk.trans_ne (ENNReal.natCast_ne_top k)), hc hf]
  ring

private theorem hasSum_event_integrals (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hN : MemLp (fun ω => (ξ.N ω).real W) 2 P)
    (hF : MeasurableSet[generateFrom ξ.rectangles] F)
    {f : ℕ → Set (Ω × (ST d × ℝ))} (hd : Pairwise (Function.onFun Disjoint f))
    (hm : ∀ i, MeasurableSet[generateFrom ξ.rectangles] (f i)) :
    HasSum (fun i => ∫ ω, ξ.compensatedEvent W (f i) ω * ξ.compensatedEvent W F ω ∂P)
      (∫ ω, ξ.compensatedEvent W (⋃ i, f i) ω * ξ.compensatedEvent W F ω ∂P) := by
  let Y := ξ.compensatedEvent W F
  let b (i : ℕ) (ω : Ω) := ξ.eventBound W (f i) ω * ‖Y ω‖
  have hY : MemLp Y 2 P := (ξ.memLp_events hW hp hf hN hF).1
  have hm' (i : ℕ) : MeasurableSet (f i) := ξ.rectangles_le _ (hm i)
  have hs : ∀ᵐ ω ∂P, HasSum (fun i => b i ω) (ξ.eventBound W (⋃ i, f i) ω * ‖Y ω‖) ∧
      HasSum (fun i => ξ.compensatedEvent W (f i) ω * Y ω)
        (ξ.compensatedEvent W (⋃ i, f i) ω * Y ω) := by
    filter_upwards [ξ.ae_nat_count hW hp hf] with ω hω
    obtain ⟨k,hk⟩ := hω
    have hs₁ := hasSum_real_sections (hk.trans_ne (ENNReal.natCast_ne_top k)) hd hm' ω
    have hs₂ := hasSum_real_sections hf hd hm' ω
    exact ⟨(hs₁.add hs₂).mul_right _, (hs₁.sub hs₂).mul_right _⟩
  refine hasSum_integral_of_dominated_convergence b ?_ ?_
    (hs.mono fun _ h => h.1.summable) ?_ (hs.mono fun _ h => h.2)
  · intro i
    exact ((ξ.memLp_events hW hp hf hN (hm i)).1.integrable_mul hY).aestronglyMeasurable
  · intro i
    filter_upwards with ω
    rw [norm_mul, Real.norm_eq_abs (ξ.compensatedEvent W (f i) ω)]
    exact mul_le_mul_of_nonneg_right (ξ.abs_compensatedEvent_le ω) (norm_nonneg _)
  · have hB := (ξ.memLp_events hW hp hf hN (MeasurableSet.iUnion hm)).2
    exact (hB.integrable_mul hY.norm).congr (hs.mono fun _ h => h.1.tsum_eq.symm)

private def covEq (ξ : Noise d P) (W : Set (ST d × ℝ))
    (E F : Set (Ω × (ST d × ℝ))) : Prop :=
  (∫ ω, ξ.compensatedEvent W E ω * ξ.compensatedEvent W F ω ∂P) =
    (P.prod (ξ.intensity.restrict W)).real (E ∩ F)

private theorem covEq_swap (ξ : Noise d P) (h : ξ.covEq W E F) : ξ.covEq W F E := by
  unfold covEq at *
  rw [Set.inter_comm F E, ← h]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

private theorem covEq_extend (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hN : MemLp (fun ω => (ξ.N ω).real W) 2 P)
    (hF : MeasurableSet[generateFrom ξ.rectangles] F)
    (hrect : ∀ R ∈ ξ.rectangles, ξ.covEq W R F)
    (hE : MeasurableSet[generateFrom ξ.rectangles] E) : ξ.covEq W E F := by
  let _ := ξ.isProbability
  let Q := P.prod (ξ.intensity.restrict W)
  have hQ : Q univ ≠ ∞ := by
    unfold Q
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ]
    exact hf
  have hF' := ξ.rectangles_le _ hF
  induction E, hE using MeasurableSpace.induction_on_inter
      (m := generateFrom ξ.rectangles) rfl ξ.event_pi with
  | empty => simp [covEq, compensatedEvent]
  | basic E hE => exact hrect _ hE
  | compl E hE ih =>
    have hE' := ξ.rectangles_le _ hE
    have hY := (ξ.memLp_events hW hp hf hN hF).1
    have hU := (ξ.memLp_events hW hp hf hN MeasurableSet.univ).1
    have hX := (ξ.memLp_events hW hp hf hN hE).1
    have hu := hrect _ ξ.univ_event
    unfold covEq at *
    have hc : (∫ ω, ξ.compensatedEvent W Eᶜ ω * ξ.compensatedEvent W F ω ∂P) =
        (∫ ω, ξ.compensatedEvent W univ ω * ξ.compensatedEvent W F ω ∂P) -
        (∫ ω, ξ.compensatedEvent W E ω * ξ.compensatedEvent W F ω ∂P) := by
      refine Eq.trans ?_ (integral_sub (hU.integrable_mul hY) (hX.integrable_mul hY))
      apply integral_congr_ae
      filter_upwards [ξ.compensatedEvent_compl hW hp hf hE'] with ω hw
      simp only [hw, Pi.sub_apply, sub_mul]
    rw [hc,hu,ih,univ_inter,show Eᶜ ∩ F = F \ (E ∩ F) by ext; simp; tauto,
      measureReal_sdiff inter_subset_right (hE'.inter hF')
        (ne_top_of_le_ne_top hQ (measure_mono (subset_univ _)))]
  | iUnion f hd hm ih =>
    have hs := ξ.hasSum_event_integrals hW hp hf hN hF hd hm
    have hc := hasSum_real_disjoint (f := fun i => f i ∩ F) hQ
      (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      (fun i => (ξ.rectangles_le _ (hm i)).inter hF')
    unfold covEq at *
    rw [Set.iUnion_inter]
    exact hs.unique (hc.congr_fun ih)

private theorem covEq_of_rectangles (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hN : MemLp (fun ω => (ξ.N ω).real W) 2 P)
    (hr : ∀ R ∈ ξ.rectangles, ∀ S ∈ ξ.rectangles, ξ.covEq W R S)
    (hE : MeasurableSet[generateFrom ξ.rectangles] E)
    (hF : MeasurableSet[generateFrom ξ.rectangles] F) : ξ.covEq W E F := by
  refine ξ.covEq_extend hW hp hf hN hF ?_ hE
  intro R hR
  exact ξ.covEq_swap (ξ.covEq_extend hW hp hf hN (measurableSet_generateFrom hR)
    (fun S hS => hr S hS R hR) hF)

variable {A D : Set Ω} {B C : Set (ST d × ℝ)}

/-- On each level of the past count the future count has mean zero. -/
private theorem past_future_zero (ξ : Noise d P) (t : ℝ≥0)
    (hA : MeasurableSet[ξ.F t] A)
    (hB : MeasurableSet B) (hpB : ∀ z ∈ B, 0 < z.1.1)
    (htB : ∀ z ∈ B, z.1.1 ≤ (t : ℝ)) (hfB : ξ.intensity B ≠ ∞)
    (hC : MeasurableSet C) (htC : ∀ z ∈ C, (t : ℝ) < z.1.1) (hfC : ξ.intensity C ≠ ∞) :
    (∫ ω in A, ξ.centeredCount B ω * ξ.centeredCount C ω ∂P) = 0 := by
  let U := fun k : ℕ => A ∩ {ω | ξ.N ω B = (k : ℝ≥0∞)}
  have hm (k : ℕ) : MeasurableSet[ξ.F t] (U k) :=
    hA.inter (measurableSet_eq_fun (ξ.adapted t B hB htB) measurable_const)
  have hm' (k : ℕ) : MeasurableSet (U k) := ξ.F.le t _ (hm k)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (Nat.cast_injective (R := ℝ≥0∞) (hi.2.symm.trans hj.2))
  have hu : A =ᵐ[P] ⋃ k, U k := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [ξ.ae_nat_count hB hpB hfB] with ω hω
    obtain ⟨k,hk⟩ := hω
    rw [mem_iUnion]
    exact ⟨fun h => ⟨k,h,hk⟩, fun ⟨_,h⟩ => h.1⟩
  have hi := ξ.integrable_centeredCount_mul hB hpB hfB hC
    (fun z hz => t.prop.trans_lt (htC z hz)) hfC
  rw [setIntegral_congr_set hu, integral_iUnion hm' hd hi.integrableOn]
  refine Eq.trans (tsum_congr (g := fun _ : ℕ => (0 : ℝ)) ?_) tsum_zero
  intro k
  rw [setIntegral_congr_fun
    (g := fun ω => ((k : ℝ) - (ξ.intensity B).toReal) * ξ.centeredCount C ω) (hm' k) ?_,
    integral_const_mul, ξ.setIntegral_centeredCount t (hm k) hC htC hfC, mul_zero]
  intro ω hω
  simp only [centeredCount, show ξ.N ω B = (k : ℝ≥0∞) from hω.2, ENNReal.toReal_natCast]

/-- Only the second count must lie entirely after t. -/
theorem setIntegral_centeredCount_mul_future (ξ : Noise d P) (t : ℝ≥0)
    (hA : MeasurableSet[ξ.F t] A)
    (hB : MeasurableSet B) (hpB : ∀ z ∈ B, 0 < z.1.1) (hfB : ξ.intensity B ≠ ∞)
    (hC : MeasurableSet C) (htC : ∀ z ∈ C, (t : ℝ) < z.1.1) (hfC : ξ.intensity C ≠ ∞) :
    (∫ ω in A, ξ.centeredCount B ω * ξ.centeredCount C ω ∂P) =
      (P A).toReal * (ξ.intensity (B ∩ C)).toReal := by
  let L := {z : ST d × ℝ | z.1.1 ≤ (t : ℝ)}
  have hL : MeasurableSet L := measurableSet_le measurable_fst.fst measurable_const
  have hp₁ : ∀ z ∈ B ∩ L, 0 < z.1.1 := fun z hz => hpB z hz.1
  have hp₂ : ∀ z ∈ B \ L, 0 < z.1.1 := fun z hz => hpB z hz.1
  have ht₂ : ∀ z ∈ B \ L, (t : ℝ) < z.1.1 := fun _ hz => lt_of_not_ge hz.2
  have hpC : ∀ z ∈ C, 0 < z.1.1 := fun z hz => t.prop.trans_lt (htC z hz)
  have hf₁ : ξ.intensity (B ∩ L) ≠ ∞ := ne_top_of_le_ne_top hfB
    (measure_mono inter_subset_left)
  have hf₂ : ξ.intensity (B \ L) ≠ ∞ := ne_top_of_le_ne_top hfB
    (measure_mono Set.sdiff_subset)
  have hd : Disjoint (B ∩ L) (B \ L) := disjoint_left.mpr fun _ h k => k.2 h.2
  have hu := ξ.centeredCount_union (hB.inter hL) hp₁ hf₁ (hB.diff hL) hp₂ hf₂ hd
  rw [Set.inter_union_sdiff] at hu
  have he : (B \ L) ∩ C = B ∩ C := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, (htC z h.2).not_ge⟩,h.2⟩⟩
  calc
    _ = ∫ ω in A, ξ.centeredCount (B ∩ L) ω * ξ.centeredCount C ω +
        ξ.centeredCount (B \ L) ω * ξ.centeredCount C ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hu] with ω hω
      simp only [hω, Pi.add_apply, add_mul]
    _ = _ := by
      rw [integral_add
        (ξ.integrable_centeredCount_mul (hB.inter hL) hp₁ hf₁ hC hpC hfC).integrableOn
        (ξ.integrable_centeredCount_mul (hB.diff hL) hp₂ hf₂ hC hpC hfC).integrableOn,
        ξ.past_future_zero t hA (hB.inter hL) hp₁ (fun _ h => h.2) hf₁ hC htC hfC,
        zero_add, ξ.setIntegral_centeredCount_mul t hA (hB.diff hL) ht₂ hf₂ hC htC hfC, he]

theorem compensatedEvent_prod (ξ : Noise d P)
    (W : Set (ST d × ℝ)) (A : Set Ω) (hB : MeasurableSet B) :
    ξ.compensatedEvent W (A ×ˢ B) = A.indicator (ξ.centeredCount (B ∩ W)) := by
  funext ω
  by_cases h : ω ∈ A
  · have he : Prod.mk ω ⁻¹' (A ×ˢ B) = B := by ext; simp [h]
    simp only [compensatedEvent, he, measureReal_def, Measure.restrict_apply hB,
      indicator_of_mem h, centeredCount]
  · have he : Prod.mk ω ⁻¹' (A ×ˢ B) = ∅ := by ext; simp [h]
    simp [compensatedEvent, he, h]

private theorem covEq_ordered (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (t : ℝ≥0) (hA : MeasurableSet[ξ.F t] A) (hD : MeasurableSet[ξ.F t] D)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (ht : ∀ z ∈ C, 0 < z.1.1 → (t : ℝ) < z.1.1) :
    ξ.covEq W (A ×ˢ B) (D ×ˢ C) := by
  have he : (fun ω => ξ.compensatedEvent W (A ×ˢ B) ω * ξ.compensatedEvent W (D ×ˢ C) ω) =
      (A ∩ D).indicator (fun ω => ξ.centeredCount (B ∩ W) ω * ξ.centeredCount (C ∩ W) ω) := by
    funext ω
    rw [ξ.compensatedEvent_prod W A hB, ξ.compensatedEvent_prod W D hC]
    by_cases ha : ω ∈ A <;> by_cases hd : ω ∈ D <;> simp [ha,hd]
  have hcov := ξ.setIntegral_centeredCount_mul_future t (hA.inter hD) (hB.inter hW)
    (fun z hz => hp z hz.2) (ne_top_of_le_ne_top hf (measure_mono inter_subset_right))
    (hC.inter hW) (fun z hz => ht z hz.1 (hp z hz.2))
    (ne_top_of_le_ne_top hf (measure_mono inter_subset_right))
  unfold covEq
  rw [he, integral_indicator (ξ.F.le t _ (hA.inter hD)), hcov, Set.prod_inter_prod,
    measureReal_def, Measure.prod_prod, Measure.restrict_apply (hB.inter hC),
    ENNReal.toReal_mul, show (B ∩ W) ∩ (C ∩ W) = (B ∩ C) ∩ W by ext; simp; tauto]

private theorem memLp_window_count (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞) :
    MemLp (fun ω => (ξ.N ω).real W) 2 P := by
  let _ := ξ.isProbability
  have hi := (ξ.memLp_centeredCount hW hp hf).add (memLp_const (ξ.intensity W).toReal)
  simpa only [Pi.add_def, centeredCount, sub_add_cancel, measureReal_def] using hi

/-- A compensated count of a predictable event is square integrable on
every finite window of positive times. -/
theorem memLp_compensatedEvent (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hE : MeasurableSet[generateFrom ξ.rectangles] E) :
    MemLp (ξ.compensatedEvent W E) 2 P :=
  (ξ.memLp_events hW hp hf (ξ.memLp_window_count hW hp hf) hE).1

/-- The covariance of compensated counts on a finite window is the
expected intensity of the intersection of the two random sections. -/
theorem event_isometry (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (hE : MeasurableSet[generateFrom ξ.rectangles] E)
    (hF : MeasurableSet[generateFrom ξ.rectangles] F) :
    (∫ ω, ξ.compensatedEvent W E ω * ξ.compensatedEvent W F ω ∂P) =
      (P.prod (ξ.intensity.restrict W) (E ∩ F)).toReal := by
  refine ξ.covEq_of_rectangles hW hp hf (ξ.memLp_window_count hW hp hf) ?_ hE hF
  rintro _ ⟨s,A,B,hA,hB,hs,rfl⟩ _ ⟨t,D,C,hD,hC,ht,rfl⟩
  rcases le_total s t with hst | hts
  · exact ξ.covEq_ordered hW hp hf t (ξ.F.mono hst _ hA) hD hB hC ht
  · exact ξ.covEq_swap (ξ.covEq_ordered hW hp hf s (ξ.F.mono hts _ hD) hA hC hB hs)

end LevyIntegration.Noise
