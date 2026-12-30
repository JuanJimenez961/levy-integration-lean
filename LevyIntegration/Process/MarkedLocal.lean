module

public import LevyIntegration.Process.MarkedMartingale

@[expose] public section

/-! # Local construction by agreement on bounded time intervals

Two L² integral processes agree wherever the integrands agree on the
whole preceding time interval. This yields a uniqueness principle for
local constructions, without choosing an exit-time convention.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R S : MarkField d Ω} {M I : ℝ≥0 → Ω → ℝ}

theorem RealPredictable.marked_locality (hR : ξ.RealPredictable R) (hS : ξ.RealPredictable S)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hs : (∫⁻ ω, ∫⁻ a, ‖S ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (hI : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t S) (I t)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ a, markTime a ∈ Ioc 0 (t:ℝ) → R ω a = S ω a) → M t ω = I t ω := by
  obtain ⟨k,hk,hu⟩ := ((hM t).converges (hR.markUpTo t)
    (markUpTo_second t h2)).exists_seq_tendsto_ae
  obtain ⟨l,hl,hv⟩ := (((hI t).converges (hS.markUpTo t)
    (markUpTo_second t hs)).comp hk.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hu,hv] with ω hm hi
  intro h
  have he : Noise.markUpTo t R ω = Noise.markUpTo t S ω := by
    funext a
    by_cases ha : markTime a ∈ Ioc 0 (t:ℝ)
    · simp [Noise.markUpTo,ha,h a ha]
    · simp [Noise.markUpTo,ha]
  apply tendsto_nhds_unique_of_eventuallyEq (hm.comp hl.tendsto_atTop) hi
  exact Eventually.of_forall fun n => by simp only [Function.comp_apply,centered,retain,he]

/-- A local marked integral is obtained from càdlàg L² integrals. On almost
every path, for each finite horizon, the fields eventually coincide at
every mark up to that horizon and the processes coincide throughout it. -/
def IsLocalMarkedIntegral (ξ : Noise d P) (R : MarkField d Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ξ.RealPredictable R ∧ Adapted ξ.F M ∧ (∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) ∧
  ∃ (U : ℕ → MarkField d Ω) (Y : ℕ → ℝ≥0 → Ω → ℝ),
    (∀ n, ξ.RealPredictable (U n)) ∧
    (∀ n, (∫⁻ ω, ∫⁻ a, ‖U n ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) ∧
    (∀ n t, ξ.CompensatedL2 (markUpTo t (U n)) (Y n t)) ∧
    (∀ n, Adapted ξ.F (Y n)) ∧ (∀ n, ∀ᵐ ω ∂P, IsCadlag (fun t => Y n t ω)) ∧
    ∀ᵐ ω ∂P, ∀ b : ℝ≥0, ∀ᶠ n in atTop,
      (∀ a, markTime a ∈ Ioc 0 (b:ℝ) → U n ω a = R ω a) ∧
      (∀ t ≤ b, Y n t ω = M t ω)

theorem IsLocalMarkedIntegral.unique (hm : ξ.IsLocalMarkedIntegral R M)
    (hi : ξ.IsLocalMarkedIntegral R I) : ∀ᵐ ω ∂P, ∀ t, M t ω = I t ω := by
  obtain ⟨_,_,hc,U,X,hu,h2,hx,_,_,he⟩ := hm
  obtain ⟨_,_,hd,V,Y,hv,h3,hy,_,_,hf⟩ := hi
  have eq (t : ℝ≥0) : M t =ᵐ[P] I t := by
    filter_upwards [he,hf,ae_all_iff.mpr fun n =>
      (hu n).marked_locality (hv n) (h2 n) (h3 n) (hx n) (hy n) t] with ω h k hl
    obtain ⟨n,⟨ha,hb⟩,ha',hb'⟩ := ((h t).and (k t)).exists
    rw [← hb t le_rfl,← hb' t le_rfl]
    exact hl n fun a hmem => (ha a hmem).trans (ha' a hmem).symm
  filter_upwards [hc,hd,ae_all_iff.mpr fun j => eq (denseSeq ℝ≥0 j)] with ω h k hdense
  intro t
  apply tendsto_nhds_unique_of_frequently_eq (h.isRightContinuous t).tendsto
    (k.isRightContinuous t).tendsto
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
  exact ⟨_,hsub hj,hdense j⟩

theorem RealPredictable.local_of_L2 (hR : ξ.RealPredictable R)
    (h2 : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) :
    ξ.IsLocalMarkedIntegral R M :=
  ⟨hR,ha,hc,fun _ => R,fun _ => M,fun _ => hR,fun _ => h2,fun _ => hM,fun _ => ha,
    fun _ => hc,ae_of_all _ fun _ _ => Eventually.of_forall fun _ =>
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- A process defined by a pathwise formula inherits adaptedness and
càdlàg paths when approximating integral processes eventually agree. -/
theorem IsLocalMarkedIntegral.of_eventually (hR : ξ.RealPredictable R)
    {U : ℕ → MarkField d Ω} {Y : ℕ → ℝ≥0 → Ω → ℝ}
    (hu : ∀ n, ξ.RealPredictable (U n))
    (h2 : ∀ n, (∫⁻ ω, ∫⁻ a, ‖U n ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hy : ∀ n t, ξ.CompensatedL2 (markUpTo t (U n)) (Y n t))
    (ha : ∀ n, Adapted ξ.F (Y n)) (hc : ∀ n, ∀ᵐ ω ∂P, IsCadlag (fun t => Y n t ω))
    (he : ∀ᵐ ω ∂P, ∀ b : ℝ≥0, ∀ᶠ n in atTop,
      (∀ a, markTime a ∈ Ioc 0 (b:ℝ) → U n ω a = R ω a) ∧
      (∀ t ≤ b, Y n t ω = M t ω)) : ξ.IsLocalMarkedIntegral R M := by
  let _ := ξ.complete
  refine ⟨hR,?_,?_,U,Y,hu,h2,hy,ha,hc,he⟩
  · intro t
    have hm : Measurable[ξ.F t] (fun ω => liminf (fun n => Y n t ω) atTop) := by
      let : MeasurableSpace Ω := ξ.F t
      exact Measurable.liminf fun n => ha n t
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (hm hA) (μ := P)
    apply EventuallyEq.preimage
    filter_upwards [he] with ω h
    have hl : Tendsto (fun n => Y n t ω) atTop (𝓝 (M t ω)) :=
      tendsto_const_nhds.congr' ((h t).mono fun _ hn => (hn.2 t le_rfl).symm)
    exact hl.liminf_eq.symm
  · filter_upwards [he,ae_all_iff.mpr hc] with ω h hω
    have localEq (t : ℝ≥0) : ∃ n, (fun s => Y n s ω) =ᶠ[𝓝 t] (fun s => M s ω) := by
      obtain ⟨n,_,hn⟩ := (h (t+1)).exists
      exact ⟨n,(gt_mem_nhds (lt_add_one t) : ∀ᶠ s in 𝓝 t, s < t + 1).mono
        fun s hs => hn s hs.le⟩
    constructor
    · intro t
      obtain ⟨n,hn⟩ := localEq t
      have hr := ((hω n).isRightContinuous t).tendsto
      rw [show Y n t ω = M t ω from hn.self_of_nhds] at hr
      exact hr.congr' (hn.filter_mono nhdsWithin_le_nhds)
    · intro t
      obtain ⟨n,hn⟩ := localEq t
      exact ⟨_,((hω n).tendsto_nhdsLT_leftLim t).congr' (hn.filter_mono nhdsWithin_le_nhds)⟩

end LevyIntegration.Noise
