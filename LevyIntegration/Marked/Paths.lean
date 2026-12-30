module

public import LevyIntegration.Marked.Jump

@[expose] public section

/-! # The uncompensated sums and the jumps of the canonical process -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

def largeProcess (ξ : Noise d P) (R : MarkField d Ω) (t : ℝ≥0) :=
  ξ.largeSum (markUpTo t R)

omit m in
theorem markUpTo_twice (R : MarkField d Ω) {s t : ℝ≥0} (h : s ≤ t) :
    markUpTo s (markUpTo t R) = markUpTo s R := by
  funext ω a
  by_cases ha : markTime a ∈ Ioc 0 (s:ℝ)
  · have h' := Ioc_subset_Ioc (le_refl (0:ℝ)) (NNReal.coe_le_coe.mpr h) ha
    simp [markUpTo,ha,h']
  simp [markUpTo,ha]

theorem RealPredictable.large_adapted (hr : ξ.RealPredictable R)
    (hf : ξ.LocalMarkCondition R) : Adapted ξ.F (ξ.largeProcess R) := by
  intro t
  have hs := (hr.markUpTo t).retained_integrable (hf t)
  have h := ((hr.markUpTo t).truncate 0).raw_adapted (hs.mono fun _ h => h 0) t
  rw [markUpTo_retain,markUpTo_twice _ le_rfl] at h
  exact h

theorem RealPredictable.large_paths (hr : ξ.RealPredictable R)
    (hf : ξ.LocalMarkCondition R) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => ξ.largeProcess R t ω) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => ξ.largeProcess R s ω) (𝓝[<] t)
        (𝓝 (ξ.largeProcess R t ω - above 0 (sliceValue (ξ.N ω) (R ω) t))) := by
  filter_upwards [ξ.ae_simpleSample,ae_all_iff.mpr (fun n : ℕ =>
    (hr.markUpTo n).retained_integrable (hf n))] with ω hs hω
  have hu (t : ℝ≥0) : ContinuousWithinAt (fun s => ξ.largeProcess R s ω) (Ioi t) t ∧
      Tendsto (fun s => ξ.largeProcess R s ω) (𝓝[<] t)
        (𝓝 (ξ.largeProcess R t ω - above 0 (sliceValue (ξ.N ω) (R ω) t))) := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    let U := Noise.markUpTo n R
    have he (s : ℝ≥0) (h : s ≤ n) :
        rawPath (ξ.N ω) (retain U 0 ω) s = ξ.largeProcess R s ω := by
      dsimp only [U]
      rw [← largeSum_upTo, markUpTo_twice _ h]
      rfl
    obtain ⟨h₁,h₂⟩ := rawPath_limits (hω n 0) t
    rw [show rawPath (ξ.N ω) (retain (Noise.markUpTo n R) 0 ω) t =
      ξ.largeProcess R t ω from he _ hn.le] at h₂
    constructor
    · have h := (h₁.mono Ioi_subset_Ici_self).tendsto
      rw [he _ hn.le] at h
      refine h.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with s h using he s h.le
    by_cases ht : 0 < t
    · have hv : sliceValue (ξ.N ω) (retain U 0 ω) t =
          above 0 (sliceValue (ξ.N ω) (R ω) t) := by
        rw [← hs.slice_transform (R ω) (above 0) (by simp [above])]
        apply setIntegral_congr_fun (measurable_markTime (measurableSet_singleton _))
        intro a ha
        have hb : markTime a ∈ Ioc 0 (↑(n:ℝ≥0):ℝ) := by
          rw [show markTime a = t from ha]
          exact ⟨ht,NNReal.coe_le_coe.mpr hn.le⟩
        simp only [U,retain,Noise.markUpTo,indicator_of_mem (mem_preimage.mpr hb)]
      rw [hv] at h₂
      refine h₂.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s h using he s ((show s < t from h).le.trans hn.le)
    rw [nonpos_iff_eq_zero.mp (not_lt.mp ht)]
    simp
  exact ⟨⟨fun t => (hu t).1,fun t => ⟨_,(hu t).2⟩⟩,fun t _ => (hu t).2⟩

theorem RealPredictable.markedJump_process (hr : ξ.RealPredictable R) (hf : ξ.LocalMarkCondition R) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, ξ.MarkedJump (Noise.markUpTo t R) (X t)) ∧ Adapted ξ.F X ∧
      ∀ᵐ ω ∂P, X 0 ω = 0 ∧ IsCadlag (fun t => X t ω) ∧
        ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
          (𝓝 (X t ω - sliceValue (ξ.N ω) (R ω) t)) := by
  obtain ⟨M,hM,hj⟩ := hr.clipped.local_marked_process hf.small
  refine ⟨M + ξ.largeProcess R,fun t => ⟨hr.markUpTo t,hf t,?_⟩,
    hM.2.1.add (hr.large_adapted hf),?_⟩
  · simpa only [Pi.add_apply,largeProcess,add_sub_cancel_right,clipped_upTo] using hM.value t
  filter_upwards [hj,hM.2.2.1,hr.large_paths hf,ξ.ae_simpleSample] with ω h hc hl hs
  refine ⟨by simp [h.1,largeProcess,largeSum_upTo,rawPath],hc.add hl.1,?_⟩
  intro t ht
  have hu := h.2 t
  have he : sliceValue (ξ.N ω) (Noise.clipped R ω) t = χ (sliceValue (ξ.N ω) (R ω) t) :=
    hs.slice_transform (R ω) χ (by simp [χ]) _
  rw [he] at hu
  have hv := hu.add (hl.2 t ht)
  rw [← add_sub_add_comm,add_comm (χ _),mark_split] at hv
  exact hv

end LevyIntegration.Noise
