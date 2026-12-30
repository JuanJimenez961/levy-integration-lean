module

public import LevyIntegration.Marked.Process

@[expose] public section

/-! # Patching square-integrable martingales on increasing energy events -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

/-- Almost surely finite energy on each bounded time interval is necessary
and sufficient. The left limits identify every jump on the same full event. -/
theorem RealPredictable.local_marked_process (hr : ξ.RealPredictable R)
    (hf : ξ.LocalMarkEnergy R) :
    ∃ X, ξ.IsLocalMarkedIntegral R X ∧ ∀ᵐ ω ∂P, X 0 ω = 0 ∧ ∀ t : ℝ≥0,
      Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 (X t ω - sliceValue (ξ.N ω) (R ω) t)) := by
  let U := ξ.markClip markSquare R
  have hp n := hr.markClip markSquare_meas markSquare_zero n
  have h2 n := hr.markClip_finite markSquare_meas markSquare_zero n
  choose Y hy ha hc _ using fun n => (hp n).exists_marked_process (h2 n)
  have hd (n) : ∀ᵐ ω ∂P, IsCadlag (fun t => Y n t ω) := (hc n).mono fun _ h => h.2.1
  let E := fun (b : ℕ) (n : ℕ) => {ω | ξ.markMass markSquare (Noise.markUpTo b R) ω ≤ n}
  have hm (b n) : MeasurableSet (E b n) :=
    measurableSet_le ((hr.markUpTo b).markMass markSquare_meas) measurable_const
  have he (b n j : ℕ) : ∀ᵐ ω ∂P, ω ∈ E b n → n ≤ j → ∀ t ≤ (b:ℝ≥0), Y n t ω = Y j t ω := by
    by_cases hn : n ≤ j
    · have h := (hp n).markClip_consistent (hp j) (h2 n) (h2 j) (hy n) (hy j) (hd n) (hd j)
        (hm b n) b (fun ω hω a hu => (hr.markClip_before markSquare_meas markSquare_zero (n := n) hω a hu).trans
          (hr.markClip_before markSquare_meas markSquare_zero (n := j) ((show ξ.markMass _ _ ω ≤ n from hω).trans
            (Nat.cast_le.mpr hn)) a hu).symm)
      exact h.mono fun _ hu hω _ => hu hω
    exact ae_of_all _ fun _ _ h => (hn h).elim
  let X := fun t ω => liminf (fun n => Y n t ω) atTop
  have hX : ∀ᵐ ω ∂P, ∀ b : ℕ, ∀ᶠ n in atTop, ω ∈ E b n ∧
      ∀ t ≤ (b:ℝ≥0), Y n t ω = X t ω := by
    filter_upwards [ae_all_iff.mpr (fun b : ℕ => hf b),ae_all_iff.mpr fun b =>
      ae_all_iff.mpr fun n => ae_all_iff.mpr (he b n)] with ω hω hag
    intro b
    obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (hω b)
    filter_upwards [eventually_ge_atTop k] with n hn
    have h : ω ∈ E b n := hk.le.trans (Nat.cast_le.mpr hn)
    refine ⟨h, fun t ht => ?_⟩
    have hu : Tendsto (fun j => Y j t ω) atTop (𝓝 (Y n t ω)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun j hj => hag b n j h hj t ht)
    exact hu.liminf_eq.symm
  refine ⟨X,IsLocalMarkedIntegral.of_eventually (U := U) hr hp h2 hy ha hd ?_,?_⟩
  · filter_upwards [hX] with ω h b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [h k] with n hn
    exact ⟨fun a hu => hr.markClip_before markSquare_meas markSquare_zero (n := n) hn.1 a
      ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.mpr hk.le)⟩,
      fun t ht => hn.2 t (ht.trans hk.le)⟩
  filter_upwards [hX,ae_all_iff.mpr hc,ξ.positiveTimes] with ω hω h hpos
  constructor
  · obtain ⟨n,_,hn⟩ := (hω 1).exists
    exact (hn 0 bot_le).symm.trans (h n).1
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  obtain ⟨n,hn,heq⟩ := (hω k).exists
  have hs : sliceValue (ξ.N ω) (U n ω) t = sliceValue (ξ.N ω) (R ω) t := by
    by_cases ht : 0 < t
    · apply setIntegral_congr_fun (measurable_markTime (measurableSet_singleton _))
      intro a ha
      have ha' : markTime a = t := ha
      exact hr.markClip_before markSquare_meas markSquare_zero (n := n) (t := k) hn a (by
        rw [ha']
        exact ⟨ht,NNReal.coe_le_coe.mpr hk.le⟩)
    have ht0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst t
    have hnull : ξ.N ω (markTime ⁻¹' ({(↑(0:ℝ≥0))} : Set ℝ)) = 0 :=
      measure_mono_null (fun a ha => le_of_eq (by simpa [markTime] using ha)) hpos
    simp only [sliceValue,Measure.restrict_eq_zero.mpr hnull,integral_zero_measure]
  have ht := (h n).2.2 t
  rw [heq t hk.le,hs] at ht
  exact ht.congr' (Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, s < t)
    fun s h => heq s (le_trans h.le hk.le))

theorem local_marked_criterion (hr : ξ.RealPredictable R) :
    (∃ X, ξ.IsLocalMarkedIntegral R X) ↔ ξ.LocalMarkEnergy R :=
  ⟨fun ⟨_,hx⟩ t => (hx.value t).finite,fun h =>
    (hr.local_marked_process h).imp fun _ hx => hx.1⟩

end LevyIntegration.Noise
