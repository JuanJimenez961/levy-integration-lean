module

public import LevyIntegration.Characteristics.Compensation

@[expose] public section

/-! # Predictability of accumulated compensating integrals -/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {α : Type*} [MeasurableSpace α] {u : α → ℝ} {μ : Measure α}

/-- Time has no atoms. This argument also works after explosion to infinity. -/
theorem predictable_cumulative {A : Ω → α → ℝ≥0∞}
    (hn : ∀ t, μ (u ⁻¹' {t}) = 0)
    (ha : ∀ t : ℝ≥0, Measurable[ξ.F t] (fun ω => ∫⁻ a in u ⁻¹' Ioc 0 (t:ℝ), A ω a ∂μ)) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω =>
      ∫⁻ a in u ⁻¹' Ioc 0 (z.1:ℝ), A z.2 a ∂μ) := by
  let r := denseSeq ℝ≥0
  let V (t : ℝ≥0) (ω : Ω) := ∫⁻ a in u ⁻¹' Ioc 0 (t:ℝ), A ω a ∂μ
  have he : (fun z : ℝ≥0 × Ω => V z.1 z.2) =
      (fun z => ⨆ k, if r k < z.1 then V (r k) z.2 else 0) := by
    funext z
    let E (k : ℕ) := if r k < z.1 then u ⁻¹' Ioc 0 (r k:ℝ) else ∅
    have hu : u ⁻¹' Ioc 0 (z.1:ℝ) =ᵐ[μ] ⋃ k, E k := by
      filter_upwards [ae_iff.mpr (show μ {a | ¬ u a ≠ (z.1:ℝ)} = 0 by
        simp only [not_not]
        exact hn z.1)] with a hne
      constructor
      · intro h
        have ht := lt_of_le_of_ne h.2 hne
        have hlt : (u a).toNNReal < z.1 := by
          exact NNReal.coe_lt_coe.mp ((Real.coe_toNNReal _ h.1.le).trans_lt ht)
        obtain ⟨_,⟨k,rfl⟩,h₁,h₂⟩ := (denseRange_denseSeq ℝ≥0).exists_between hlt
        refine mem_iUnion.mpr ⟨k,?_⟩
        unfold E
        rw [ite_eq_left (show r k < z.1 from h₂)]
        exact ⟨h.1,Real.toNNReal_le_iff_le_coe.mp h₁.le⟩
      · intro h
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        unfold E at hk
        split at hk
        · next hlt => exact ⟨hk.1,hk.2.trans (NNReal.coe_le_coe.mpr hlt.le)⟩
        · exact (notMem_empty a hk).elim
    have hd : Directed (· ⊆ ·) E := by
      intro i j
      by_cases hi : r i < z.1
      · by_cases hj : r j < z.1
        · rcases le_total (r i) (r j) with h|h
          · refine ⟨j,?_,Subset.rfl⟩
            simp only [E,ite_eq_left hi,ite_eq_left hj]
            exact preimage_mono (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr h))
          · refine ⟨i,Subset.rfl,?_⟩
            simp only [E,ite_eq_left hi,ite_eq_left hj]
            exact preimage_mono (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr h))
        exact ⟨i,Subset.rfl,by simp [E,hj]⟩
      exact ⟨j,by simp [E,hi],Subset.rfl⟩
    unfold V
    rw [Measure.restrict_congr_set hu,setLIntegral_iUnion_of_directed _ hd]
    apply iSup_congr
    intro k
    by_cases hk : r k < z.1 <;> simp [E,hk]
  change Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω => V z.1 z.2)
  rw [he]
  apply Measurable.iSup
  intro k
  apply measurable_of_Ioi
  intro b
  have h : (fun z : ℝ≥0 × Ω => if r k < z.1 then V (r k) z.2 else 0) ⁻¹' Ioi b =
      Ioi (r k) ×ˢ {ω | b < V (r k) ω} := by
    ext z
    by_cases hz : r k < z.1 <;> simp [hz]
  rw [h]
  exact measurableSet_predictable_Ioi_prod (𝓕 := ξ.F)
    (measurableSet_lt measurable_const (ha _))

theorem MarkedPredictable.adapted {A : Ω → Mark d → ℝ≥0∞} (h : ξ.MarkedPredictable A)
    (t : ℝ≥0) :
    Measurable[ξ.F t] (fun ω => ∫⁻ a in markTime ⁻¹' Ioc 0 (t:ℝ), A ω a ∂ξ.intensity) := by
  let _ := ξ.sigmaFinite
  let c : ℝ → Iic t := fun s => ⟨min s.toNNReal t,min_le_right _ _⟩
  have mc : Measurable c := (continuous_real_toNNReal.measurable.min measurable_const).subtype_mk
  let B := fun z : Mark d × Ω => A z.2 ((((c z.1.1.1).val:ℝ),z.1.1.2),z.1.2)
  have he (ω : Ω) : (∫⁻ a in markTime ⁻¹' Ioc 0 (t:ℝ), A ω a ∂ξ.intensity) =
      ∫⁻ a in markTime ⁻¹' Ioc 0 (t:ℝ), B (a,ω) ∂ξ.intensity := by
    refine setLIntegral_congr_fun (measurable_markTime measurableSet_Ioc) (fun a ha => ?_)
    change 0 < a.1.1 ∧ a.1.1 ≤ (t:ℝ) at ha
    have hc : ((c a.1.1).val:ℝ) = a.1.1 := by
      simp only [c,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ha.2),Real.coe_toNNReal _ ha.1.le]
    simp only [B,hc,Prod.mk.eta]
  simp_rw [he]
  have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := t)
  unfold MarkedPredictable at h
  rw [← BorelSpace.measurable_eq,← BorelSpace.measurable_eq] at h
  let : MeasurableSpace Ω := ξ.F t
  have mb : Measurable B := h.comp (((mi.comp
    ((mc.comp measurable_fst.fst.fst).prodMk measurable_snd)).prodMk
      measurable_fst.fst.snd).prodMk measurable_fst.snd)
  exact mb.lintegral_prod_left'

theorem MarkedPredictable.accumulated {A : Ω → Mark d → ℝ≥0∞} (h : ξ.MarkedPredictable A) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω =>
      ∫⁻ a in markTime ⁻¹' Ioc 0 (z.1:ℝ), A z.2 a ∂ξ.intensity) :=
  predictable_cumulative ξ.intensity_time_null h.adapted

end LevyIntegration.Noise
