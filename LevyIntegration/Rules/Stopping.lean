module

public import LevyIntegration.Rules.Process
public import LevyIntegration.Gaussian.Closed
import all LevyIntegration.Process.Integral

@[expose] public section

/-! # Stopping a local, order-continuous Daniell rule

An integral is first evaluated at countably valued stopping times by
locality. Upper approximations give the result for arbitrary stops.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

theorem IsProcess.sub (hx : D.IsProcess H X) (hy : D.IsProcess G Y)
    (hd : D.OrderContinuousOnSimple) : D.IsProcess (H-G) (X-Y) := by
  refine ⟨hx.predictable.sub hy.predictable,fun t => ?_⟩
  rw [GaussianWhite.upTo_sub]
  exact (hx.value t).sub (hy.value t) hd (hx.predictable.upTo t) (hy.predictable.upTo t)

theorem IsProcess.integrable_stop (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hτ : IsStoppingTime ξ.F τ) (t : ℝ≥0) : D.DaniellIntegrable (upTo t (stopAt τ H)) :=
  (hx.value t).integrable.mono hd (hx.predictable.upTo t)
    ((hx.predictable.stopAt hτ).upTo t) (upTo_stopAt_le τ H t)

theorem IsProcess.stopped_countable (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (hτ : IsStoppingTime ξ.F τ) (hc : (range τ).Countable) :
    D.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  have hp := hx.predictable.stopAt hτ
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨I,hi⟩ := (hx.integrable_stop hd hτ t).exists_extension (hp.upTo t)
  apply hi.congr
  have he : ∀ᵐ ω ∂P, ∀ i ∈ capTime t '' range τ, capTime t (τ ω) = i → I ω = X i ω := by
    rw [ae_ball_iff (hc.image _)]
    intro i _
    have hm := capTime_eq_measurable hτ t i
    refine (ae_restrict_iff' hm).mp (hi.locality (hx.value i) hd hl (hp.upTo t)
      (hx.predictable.upTo i) hm ?_)
    intro ω hω y
    rw [upTo_stopAt]
    exact congrArg (fun r => upTo r H (y,ω)) (show capTime t (τ ω) = i from hω)
  filter_upwards [he] with ω hω
  exact hω _ ⟨τ ω,mem_range_self _,rfl⟩ rfl

theorem IsProcess.stopped (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    D.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  let a := TopologicalSpace.denseSeq ℝ≥0
  have ha := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hu n := hx.stopped_countable hd hl (upper_stopping a hτ n) (upper_finite a τ n).countable
  have hp := hx.predictable.stopAt hτ
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨I,hi⟩ := (hx.integrable_stop hd hτ t).exists_extension (hp.upTo t)
  have hf n := (hu n).predictable.upTo t
  have hm := (hx.value t).integrable.dominated hd (hx.predictable.upTo t)
    (fun n => (hf n).sub (hp.upTo t)) (fun n z => by
      obtain ⟨y,ω⟩ := z
      rw [Pi.sub_apply,upTo_stopAt,upTo_stopAt]
      exact abs_cutoff_sub_le t _ (capTime_le t _) _ (capTime_mono t (le_upper a _ n)) H _)
    (cutoff_sub_tendsto ha t τ H)
  obtain ⟨k,hk,hsub⟩ :=
    (hi.tendsto_of_mean hd (hp.upTo t) hf (fun j => (hu j).value t) hm).exists_seq_tendsto_ae
  apply hi.congr
  filter_upwards [hr,hsub] with ω hω hlo
  have hr' := continuousWithinAt_Ioi_iff_Ici.mp (hω (capTime t (τ ω)))
  exact tendsto_nhds_unique hlo (hr'.tendsto.comp
    ((upper_tendsto a ha (τ ω) t).comp hk.tendsto_atTop))

theorem IsProcess.stopped_indistinguishable (hx : D.IsProcess H X)
    (hd : D.OrderContinuousOnSimple) (hl : D.Local) (hτ : IsStoppingTime ξ.F τ)
    (hy : D.IsProcess (stopAt τ H) Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = stoppedProcess X τ t ω :=
  hy.indistinguishable (hx.stopped hd hl hτ hr) hs
    (hr.mono fun ω h => rightContinuous_capTime h (τ ω))

end SimpleRule
end LevyIntegration.Noise
