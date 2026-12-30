module

public import LevyIntegration.Marked.Dominated
public import LevyIntegration.Marked.Gluing
import all LevyIntegration.Process.Integral

@[expose] public section

/-! # Stopping of compensated integrals for general predictable marks -/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
variable {τ : Ω → WithTop ℝ≥0}

omit m in
theorem markUpTo_stop (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (R : MarkField d Ω) (ω : Ω) :
    markUpTo t (markStop τ R) ω = markUpTo (capTime t (τ ω)) R ω :=
  funext fun a => upTo_stopAt t τ (fun _ : ST d × Ω => R ω a) a.1 ω

theorem LocalMarkEnergy.stop (he : ξ.LocalMarkEnergy R) (τ : Ω → WithTop ℝ≥0) :
    ξ.LocalMarkEnergy (markStop τ R) := by
  intro t
  filter_upwards [he t] with ω h
  refine ne_top_of_le_ne_top h (lintegral_mono fun a => ?_)
  simp only [markStop,markUpTo,indicator]
  split_ifs <;> simp

theorem IsLocalMarkedIntegral.energy (hx : ξ.IsLocalMarkedIntegral R X) :
    ξ.LocalMarkEnergy R := fun t => (hx.value t).finite

theorem IsLocalMarkedIntegral.value_countable (hx : ξ.IsLocalMarkedIntegral R X)
    (hτ : IsStoppingTime ξ.F τ) (hc : (range τ).Countable) (t : ℝ≥0) :
    ξ.LocalCompensated (markUpTo t (markStop τ R)) (stoppedProcess X τ t) := by
  obtain ⟨I,hi⟩ := ((hx.1.markStop hτ).markUpTo t).exists_localCompensated (hx.energy.stop τ t)
  apply hi.congr
  have he : ∀ᵐ ω ∂P, ∀ i ∈ capTime t '' range τ, capTime t (τ ω) = i → I ω = X i ω := by
    rw [ae_ball_iff (hc.image _)]
    intro i _
    filter_upwards [hi.agree (hx.value i)] with ω hω h
    exact hω (by rw [markUpTo_stop,h])
  filter_upwards [he] with ω hω
  exact hω _ ⟨τ ω,mem_range_self _,rfl⟩ rfl

theorem IsLocalMarkedIntegral.stopped_value (hx : ξ.IsLocalMarkedIntegral R X)
    (hτ : IsStoppingTime ξ.F τ) (t : ℝ≥0) :
    ξ.LocalCompensated (markUpTo t (markStop τ R)) (stoppedProcess X τ t) := by
  let a := denseSeq ℝ≥0
  have ha := denseRange_denseSeq ℝ≥0
  have hu (n) := hx.value_countable (upper_stopping a hτ n) (upper_finite a τ n).countable t
  obtain ⟨I,hi⟩ := ((hx.1.markStop hτ).markUpTo t).exists_localCompensated (hx.energy.stop τ t)
  have hl := hi.tendsto hu (hx.energy t) (fun j ω z => by
    rw [markUpTo_stop,markUpTo_stop]
    exact abs_cutoff_sub_le t _ (capTime_le t _) _ (capTime_mono t (le_upper a _ j))
      (fun _ : ST d × Ω => R ω z) (z.1,ω))
    (fun ω z => cutoff_sub_tendsto ha t τ (fun _ : ST d × Ω => R ω z) (z.1,ω))
  obtain ⟨k,hk,hsub⟩ := hl.exists_seq_tendsto_ae
  apply hi.congr
  filter_upwards [hx.2.2.1,hsub] with ω hω hlo
  have hr := continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous (capTime t (τ ω)))
  exact tendsto_nhds_unique hlo (hr.tendsto.comp
    ((upper_tendsto a ha (τ ω) t).comp hk.tendsto_atTop))

theorem IsLocalMarkedIntegral.congr (hx : ξ.IsLocalMarkedIntegral R X)
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : ξ.IsLocalMarkedIntegral R Y := by
  obtain ⟨hp,_,_,U,Z,hu,h2,hz,ha,hc,hl⟩ := hx
  refine IsLocalMarkedIntegral.of_eventually hp hu h2 hz ha hc ?_
  filter_upwards [he,hl] with ω h hω
  exact fun b => (hω b).mono fun n hn =>
    ⟨hn.1,fun t ht => (hn.2 t ht).trans (h t)⟩

theorem IsLocalMarkedIntegral.of_values (hr : ξ.RealPredictable R)
    (hx : ∀ t, ξ.LocalCompensated (markUpTo t R) (X t))
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.IsLocalMarkedIntegral R X := by
  obtain ⟨Y,hy,_⟩ := hr.local_marked_process (fun t => (hx t).finite)
  exact hy.congr (rightContinuous_ae_eq (fun t => (hy.value t).unique (hx t))
    (hy.2.2.1.mono fun _ h => h.isRightContinuous) hc)

theorem IsLocalMarkedIntegral.zero (hx : ξ.IsLocalMarkedIntegral R X) :
    ∀ᵐ ω ∂P, X 0 ω = 0 := by
  obtain ⟨Y,hy,h⟩ := hx.1.local_marked_process hx.energy
  filter_upwards [hx.unique hy,h] with ω he hz
  exact (he 0).trans hz.1

theorem IsLocalMarkedIntegral.stopped (hx : ξ.IsLocalMarkedIntegral R X)
    (hτ : IsStoppingTime ξ.F τ) :
    ξ.IsLocalMarkedIntegral (markStop τ R) (stoppedProcess X τ) :=
  of_values (hx.1.markStop hτ) (hx.stopped_value hτ)
    (hx.2.2.1.mono fun _ h => rightContinuous_capTime h.isRightContinuous _)

theorem IsLocalMarkedIntegral.indicator_stopped (hx : ξ.IsLocalMarkedIntegral R X)
    (hτ : IsStoppingTime ξ.F τ) :
    ξ.IsLocalMarkedIntegral (markStop τ R)
      (stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (X i)) τ) := by
  refine (hx.stopped hτ).congr ?_
  filter_upwards [hx.zero] with ω hω
  intro t
  by_cases h : ⊥ < τ ω
  · simp only [stoppedProcess,indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]
  have he : τ ω = ⊥ := not_bot_lt_iff.mp h
  simp only [stoppedProcess,indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from h),
    he,min_eq_right bot_le]
  exact hω

end LevyIntegration.Noise
