module

public import LevyIntegration.LargeMarks
public import LevyIntegration.NullTransfer

@[expose] public section

/-! Adapted counts of predictable sets on deterministic time windows. -/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal

namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- A predictable count on a finite window up to time t is known at t. -/
theorem adapted_countIn_finite (ξ : Noise d P) (t : ℝ≥0)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hbound : ∀ z ∈ W, z.1.1 ≤ (t : ℝ))
    (hfin : ξ.intensity W ≠ ∞)
    {E : Set (Ω × (ST d × ℝ))} (hE : MeasurableSet[generateFrom ξ.rectangles] E) :
    Measurable[ξ.F t] (ξ.countIn W E) := by
  let _ := ξ.complete
  have hmW := ξ.adapted t W hW hbound
  induction E, hE using MeasurableSpace.induction_on_inter
      (m := generateFrom ξ.rectangles) rfl ξ.rectangles_inter with
  | empty =>
    have he : ξ.countIn W ∅ = 0 := by ext; simp [countIn]
    rw [he]
    exact measurable_const
  | basic E hE =>
    obtain ⟨s,A,B,hA,hB,hs,rfl⟩ := hE
    have he : ξ.countIn W (A ×ˢ B) =
        A.indicator (fun ω => ξ.N ω (B ∩ W)) := by
      funext ω
      by_cases h : ω ∈ A
      · have hE : Prod.mk ω ⁻¹' (A ×ˢ B) = B := by ext; simp [h]
        rw [countIn,hE,Measure.restrict_apply hB,Set.indicator_of_mem h]
      · have hE : Prod.mk ω ⁻¹' (A ×ˢ B) = ∅ := by ext; simp [h]
        rw [countIn,hE,measure_empty,Set.indicator_of_notMem h]
    rw [he]
    rcases le_or_gt s t with hst | hts
    · exact (ξ.adapted t _ (hB.inter hW) (fun z hz => hbound z hz.2)).indicator
        (ξ.F.mono hst _ hA)
    · have he' : B ∩ W = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro z hz
        exact (not_lt_of_ge (hbound z hz.2))
          (lt_trans (show (t : ℝ) < s from hts) (hs z hz.1 (hpos z hz.2)))
      have he0 : A.indicator (fun ω => ξ.N ω (B ∩ W)) = 0 := by
        funext ω
        by_cases h : ω ∈ A <;> simp [h,he']
      rw [he0]
      exact measurable_const
  | compl E hE ih =>
    have hE' := ξ.rectangles_le _ hE
    have he : ξ.countIn W Eᶜ =ᵐ[P] ((fun ω => ξ.N ω W) - ξ.countIn W E) := by
      filter_upwards [ξ.ae_nat_count hW hpos hfin] with ω hω
      obtain ⟨j,hj⟩ := hω
      have hlt : ξ.countIn W E ω ≠ ∞ := by
        unfold countIn
        rw [Measure.restrict_apply' hW]
        exact ne_top_of_le_ne_top (hj.trans_ne (ENNReal.natCast_ne_top j))
          (measure_mono inter_subset_right)
      unfold countIn at *
      rw [Set.preimage_compl, measure_compl (hE'.preimage measurable_prodMk_left) hlt,
        Measure.restrict_apply_univ, Pi.sub_apply]
    intro A hA
    exact Filtration.IsComplete.measurableSet_of_ae_eq ((hmW.sub ih) hA) (he.preimage A)
  | iUnion f hfd hfm ih =>
    have he : ξ.countIn W (⋃ i, f i) = fun ω => ∑' i, ξ.countIn W (f i) ω := by
      funext ω
      unfold countIn
      rw [Set.preimage_iUnion]
      exact measure_iUnion (fun i j hij => Disjoint.preimage _ (hfd hij))
        (fun i => (ξ.rectangles_le _ (hfm i)).preimage measurable_prodMk_left)
    rw [he]
    let _ : MeasurableSpace Ω := ξ.F t
    exact Measurable.tsum ih

/-- No finiteness assumption is needed on the whole region. -/
theorem adapted_countIn (ξ : Noise d P) (t : ℝ≥0)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hbound : ∀ z ∈ W, z.1.1 ≤ (t : ℝ))
    {E : Set (Ω × (ST d × ℝ))} (hE : MeasurableSet[generateFrom ξ.rectangles] E) :
    Measurable[ξ.F t] (ξ.countIn W E) := by
  let Wn := fun n => W ∩ spanningSets ξ.intensity n
  have hWn : ∀ n, MeasurableSet (Wn n) := fun n =>
    hW.inter (measurableSet_spanningSets ξ.intensity n)
  have hm : ∀ n, Measurable[ξ.F t] (ξ.countIn (Wn n) E) := fun n =>
    ξ.adapted_countIn_finite t (hWn n) (fun z hz => hpos z hz.1)
      (fun z hz => hbound z hz.1) (ne_top_of_le_ne_top
        (measure_spanningSets_lt_top ξ.intensity n).ne (measure_mono inter_subset_right)) hE
  have he : ξ.countIn W E = fun ω => ⨆ n, ξ.countIn (Wn n) E ω := by
    funext ω
    unfold countIn
    simp_rw [Measure.restrict_apply' hW, Measure.restrict_apply' (hWn _)]
    have hmono : Monotone (fun n => (Prod.mk ω ⁻¹' E) ∩ Wn n) := by
      intro i j hij z hz
      exact ⟨hz.1,hz.2.1,spanningSets_mono hij hz.2.2⟩
    rw [← hmono.measure_iUnion]
    simp only [Wn, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [he]
  exact Measurable.iSup hm

end LevyIntegration.Noise
