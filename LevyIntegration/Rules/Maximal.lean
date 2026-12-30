module

public import LevyIntegration.Rules.Stopping
public import LevyIntegration.Estimates.Crossing

@[expose] public section

/-! # Uniform convergence on compact intervals from a local Daniell mean

The upper endpoint is included. The estimate uses the stopped integral of
the original field and requires no moment bounds.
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

open MaximalInequality

/-- A bound on the truncated first moments at stopping times controls
the maximum, including the right endpoint. The paths need only be
right-continuous almost surely. -/
theorem maximal_of_stopped {ℱ : Filtration ℝ≥0 m} (ha : Adapted ℱ X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (t : ℝ≥0)
    {c ε : ℝ≥0∞} (he : 0 < ε) (hs : ∀ τ, IsStoppingTime ℱ τ →
      AEMeasurable (stoppedProcess X τ t) P ∧
      (∫⁻ ω, min 1 ‖stoppedProcess X τ t ω‖ₑ ∂P) ≤ c) :
    P {ω | ε < runningSup X t ω} ≤ c / min 1 ε := by
  let A := fun n => {ω | ε < ENNReal.ofReal (peak X (sampleTimes t n) ω)}
  have hm : Monotone A := by
    intro i j hij ω hi
    apply lt_of_lt_of_le (show ε < ENNReal.ofReal (peak X (sampleTimes t i) ω) from hi)
    refine ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr (Finset.sup_mono ?_))
    exact Finset.insert_subset_insert t (Finset.filter_subset_filter _
      (Finset.image_mono _ (Finset.range_mono hij)))
  have hsub : {ω | ε < runningSup X t ω} ≤ᵐ[P] ⋃ n, A n := by
    filter_upwards [hr] with ω hω
    simp only [A,mem_ofPred_eq,runningSup_eq hω,lt_iSup_iff,mem_iUnion]
    exact id
  apply (measure_mono_ae hsub).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨τ,hτ,hb⟩ := peak_stop ha (sampleTimes_le t n) ⟨t,Finset.mem_insert_self _ _⟩ 1 ε
  simp only [ENNReal.rpow_one] at hb
  obtain ⟨hmτ,hb'⟩ := hs τ hτ
  have hm' : AEMeasurable (fun ω => min 1 ‖stoppedProcess X τ t ω‖ₑ) P :=
    aemeasurable_const.min hmτ.eNorm
  refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hm' (lt_min zero_lt_one he).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))).trans
    (ENNReal.div_le_div_right hb' _))
  intro ω hω
  exact min_le_min le_rfl (hb ω (le_of_lt hω))

theorem IsProcess.maximal (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (t : ℝ≥0)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    P {ω | ε < runningSup X t ω} ≤ D.mean (upTo t H) / min 1 ε := by
  apply maximal_of_stopped ha hr t he
  intro τ hτ
  have hu := hx.stopped hd hl hτ hr
  have hv := hu.value t
  exact ⟨hv.aemeasurable,(hv.mean_bound hd (hu.predictable.upTo t)).trans
    (D.mean_mono (upTo_stopAt_le _ _ _))⟩

theorem IsProcess.uniform_bound (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (t : ℝ≥0)
    {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ s ≤ t, ε < |X s ω|} ≤ D.mean (upTo t H) / min 1 (ENNReal.ofReal ε) := by
  refine (measure_mono ?_).trans (hx.maximal hd hl ha hr t (ENNReal.ofReal_pos.mpr he))
  rintro ω ⟨s,hs,h⟩
  exact lt_of_lt_of_le (by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_ofReal_iff (he.trans h) |>.mpr h) (le_runningSup X hs ω)

theorem IsProcess.ucp (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hv : ∀ n, D.IsProcess (F n) (V n)) (had : ∀ n, Adapted ξ.F (V n))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V n t ω))
    (t : ℝ≥0) (hm : Tendsto (fun n => D.mean (upTo t (F n-H))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) := by
  have hpos := lt_min (show (0:ℝ≥0∞) < 1 from zero_lt_one) (ENNReal.ofReal_pos.mpr he)
  have h := ENNReal.Tendsto.mul_const hm (b := (min 1 (ENNReal.ofReal ε))⁻¹)
    (.inr (ENNReal.inv_ne_top.mpr hpos.ne'))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => ?_)
  rw [← div_eq_mul_inv]
  refine ((hv n).sub hx hd).uniform_bound hd hl ((had n).sub ha) ?_ t he
  filter_upwards [hc n,hr] with ω hw hz
  exact fun s => (hw s).sub (hz s)

end SimpleRule
end LevyIntegration.Noise
