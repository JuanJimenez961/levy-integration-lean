module

public import LevyIntegration.Process.Approximation

@[expose] public section

/-!
# Stopping the integral at an arbitrary stopping time

For an arbitrary family of representatives the stopped integral is the
limit in probability of evaluations at finite grids. For right-continuous
versions this is the ordinary evaluation of the process at the stopped time.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {τ : Ω → WithTop ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ}

/-- No path regularity is needed at countably valued stopping times. -/
theorem IsIntegralProcess.stopped_countable (hX : ξ.IsIntegralProcess H X)
    (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ) (hc : (range τ).Countable) :
    ξ.IsIntegralProcess (stopAt τ H) (stoppedProcess X τ) := by
  intro t
  obtain ⟨I,hi⟩ := integral_exists ((hH.stopAt hτ).upTo t) (hX.locally.stopAt τ t)
  have he : ∀ᵐ ω ∂P, ∀ i ∈ capTime t '' range τ, capTime t (τ ω) = i → I ω = X i ω := by
    rw [ae_ball_iff (hc.image _)]
    intro i _
    have hm := capTime_eq_measurable hτ t i
    refine (ae_restrict_iff' hm).mp (hi.locality (hX i) hm ?_)
    intro ω hω y
    rw [upTo_stopAt]
    exact congrArg (fun r => upTo r H (y,ω)) (show capTime t (τ ω) = i from hω)
  refine ⟨hi.1, hi.2.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [he] with ω hω
  exact hω _ ⟨τ ω,mem_range_self _,rfl⟩ rfl

omit m in
private theorem abs_cutoff_sub_le (t u : ℝ≥0) (hut : u ≤ t) (v : ℝ≥0)
    (hvu : v ≤ u) (H : Field d Ω) (z : ST d × Ω) :
    |upTo u H z - upTo v H z| ≤ |upTo t H z| := by
  have hu : (u:ℝ) ≤ t := hut
  have hv : (v:ℝ) ≤ u := hvu
  simp only [upTo, indicator, mem_ofPred_eq]
  split_ifs <;> simp <;> grind

omit m in
private theorem cutoff_sub_tendsto {a : ℕ → ℝ≥0} (ha : DenseRange a)
    (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (H : Field d Ω) (z : ST d × Ω) :
    Tendsto (fun j => (upTo t (stopAt (fun ω => upper a (τ ω) j) H) -
      upTo t (stopAt τ H)) z) atTop (𝓝 0) := by
  obtain ⟨y,ω⟩ := z
  let v := capTime t (τ ω)
  let u j := capTime t (upper a (τ ω) j)
  have hlim : Tendsto (fun j => (u j : ℝ)) atTop (𝓝 (v:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp (upper_tendsto a ha (τ ω) t)).1
  refine tendsto_const_nhds.congr' ?_
  by_cases hv : y.1 ≤ (v:ℝ)
  · filter_upwards with j
    have hu : (v:ℝ) ≤ (u j:ℝ) := capTime_mono t (le_upper a (τ ω) j)
    simp only [Pi.sub_apply,upTo_stopAt]
    change 0 = upTo (u j) H (y,ω) - upTo v H (y,ω)
    simp only [upTo,indicator,mem_ofPred_eq,hv,hv.trans hu,and_true,sub_self]
  · filter_upwards [hlim.eventually (gt_mem_nhds (lt_of_not_ge hv))] with j hj
    simp only [Pi.sub_apply,upTo_stopAt]
    change 0 = upTo (u j) H (y,ω) - upTo v H (y,ω)
    have hx : ¬ y.1 ≤ (u j:ℝ) := not_le_of_gt hj
    simp [upTo,indicator,hv,hx]

/-- Even before choosing any right-continuous version, evaluations on a
nested sequence of upper grids converge in probability to the stopped
integral. Any dense sequence generates such grids. -/
theorem IsIntegralProcess.stopped_limit (hX : ξ.IsIntegralProcess H X)
    (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ)
    (hY : ξ.IsIntegralProcess (stopAt τ H) Y) (t : ℝ≥0)
    {a : ℕ → ℝ≥0} (ha : DenseRange a) :
    TendstoInMeasure P (fun j => stoppedProcess X (fun ω => upper a (τ ω) j) t)
      atTop (Y t) := by
  let U j ω := upper a (τ ω) j
  have hs j := upper_stopping a hτ j
  have hF j := (hH.stopAt (hs j)).upTo t
  have hG := (hH.stopAt hτ).upTo t
  have hI j := hX.stopped_countable hH (hs j) (upper_finite a τ j).countable t
  have hb : ∀ j z, |(upTo t (stopAt (U j) H) - upTo t (stopAt τ H)) z| ≤ |upTo t H z| := by
    rintro j ⟨y,ω⟩
    rw [Pi.sub_apply, upTo_stopAt, upTo_stopAt]
    exact abs_cutoff_sub_le t _ (capTime_le t _) _ (capTime_mono t (le_upper a _ j)) H _
  have hlim := dominated_limit (hH.upTo t) (hX t).1 (fun j => (hF j).sub hG)
    (fun j => ξ.linear (hF j) hG (hI j) (hY t)) hb (cutoff_sub_tendsto ha t τ H)
  rw [tendstoInMeasure_iff_norm] at hlim ⊢
  simpa only [Pi.sub_apply, sub_zero] using hlim

/-- Stopping identity for an arbitrary stopping time, including the value ∞.
The stochastic interval includes the jump at τ. -/
theorem IsIntegralProcess.stopped (hX : ξ.IsIntegralProcess H X) (hH : ξ.Predictable H)
    (hτ : IsStoppingTime ξ.F τ) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.IsIntegralProcess (stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨Y,hY⟩ := integral_process_exists (hH.stopAt hτ) (hX.locally.stopAt τ)
  intro t
  obtain ⟨ns,hns,hsub⟩ := (hX.stopped_limit hH hτ hY t
    (denseRange_denseSeq ℝ≥0)).exists_seq_tendsto_ae
  refine ⟨(hY t).1, (hY t).2.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [hr,hsub] with ω hω hlo
  have hr' := continuousWithinAt_Ioi_iff_Ici.mp (hω (capTime t (τ ω)))
  have hseq := (upper_tendsto _ (denseRange_denseSeq ℝ≥0) (τ ω) t).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hlo (hr'.tendsto.comp hseq)

end LevyIntegration.Noise
