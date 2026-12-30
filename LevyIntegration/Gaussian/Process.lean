module

public import LevyIntegration.Gaussian.LocalAlgebra
public import LevyIntegration.Gaussian.EnergyMean
public import LevyIntegration.Process.Cadlag
import all LevyIntegration.Process.Integral

@[expose] public section

/-! # Time restrictions and stopping of the Gaussian Daniell integral -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- Finite energy almost surely on each bounded time interval, over all space. -/
def LocallyFiniteEnergy (H : Field d Ω) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, ∀ᵐ ω ∂P, pathEnergy (upTo t H) ω ≠ ∞

/-- Values at deterministic times. Path regularity is proved separately. -/
structure IsProcess (W : ξ.GaussianWhite) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  value : ∀ t, W.LocalIntegral (upTo t H) (X t)

theorem IsProcess.finite (hx : W.IsProcess H X) : LocallyFiniteEnergy H P :=
  fun t => (hx.value t).finite

theorem exists_process (W : ξ.GaussianWhite) (hp : ξ.Predictable H) (he : LocallyFiniteEnergy H P) :
    ∃ X, W.IsProcess H X := by
  choose X hx using fun t => W.exists_local (hp.upTo t) (he t)
  exact ⟨X,hp,hx⟩

theorem IsProcess.unique (hx : W.IsProcess H X) (hy : W.IsProcess H Y) (t : ℝ≥0) :
    X t =ᵐ[P] Y t :=
  (hx.value t).unique (hy.value t)

theorem IsProcess.congr (hx : W.IsProcess H X) (he : ∀ t, X t =ᵐ[P] Y t) :
    W.IsProcess H Y :=
  ⟨hx.predictable,fun t => (hx.value t).congr (he t)⟩

theorem IsProcess.zero (hx : W.IsProcess H X) : X 0 =ᵐ[P] 0 := by
  have he : upTo 0 H = 0 := by
    ext z
    simp [upTo,indicator,show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from
      fun _ h => not_lt_of_ge h.2 h.1]
  have h := hx.value 0
  rw [he] at h
  exact h.unique W.integral_zero.localIntegral

theorem IsProcess.sub (hx : W.IsProcess H X) (hy : W.IsProcess G Y) :
    W.IsProcess (H-G) (X-Y) := by
  refine ⟨hx.predictable.sub hy.predictable,fun t => ?_⟩
  rw [show upTo t (H-G) = upTo t H - upTo t G from by
    funext z
    simp only [upTo,indicator,Pi.sub_apply]
    split <;> simp]
  exact (hx.value t).sub (hy.value t)

theorem IsProcess.add (hx : W.IsProcess H X) (hy : W.IsProcess G Y) :
    W.IsProcess (H+G) (X+Y) := by
  refine ⟨hx.predictable.add hy.predictable,fun t => ?_⟩
  rw [show upTo t (H+G) = upTo t H + upTo t G from by
    funext z
    simp only [upTo,indicator,Pi.add_apply]
    split <;> simp]
  exact (hx.value t).add (hy.value t)

theorem IsProcess.smul (hx : W.IsProcess H X) (c : ℝ) :
    W.IsProcess (c • H) (c • X) := by
  refine ⟨hx.predictable.smul c,fun t => ?_⟩
  have he : upTo t (c • H) = c • upTo t H := by
    funext z
    simp only [upTo,indicator,Pi.smul_apply]
    split <;> simp
  rw [he]
  exact (hx.value t).smul c

theorem Integral.past_measurable (hi : W.Integral H I) (t : ℝ≥0)
    (hz : ∀ z, (t:ℝ) < z.1.1 → H z = 0) : Measurable[ξ.F t] I := by
  let _ := ξ.complete
  obtain ⟨_,x,hx,hy⟩ := hi
  obtain ⟨Z,hm,he⟩ := W.past t x (hx.mono fun z h hlt => h.symm.trans (hz z hlt))
  intro A hA
  exact Filtration.IsComplete.measurableSet_of_ae_eq (hm hA) (μ := P)
    (EventuallyEq.preimage (hy.trans he.symm) _)

theorem IsProcess.adapted (hx : W.IsProcess H X) : Adapted ξ.F X := by
  let _ := ξ.complete
  intro t
  have hp := hx.predictable.upTo t
  choose K hk using fun n => W.exists_integral
    ((predictable_stopRegion hp n).indicator hp) (stopped_square hp n)
  have hmK (n) : Measurable[ξ.F t] (K n) := by
    refine (hk n).past_measurable t ?_
    intro z hz
    by_cases h : z ∈ stopRegion (upTo t H) n
    · rw [indicator_of_mem h]
      simp [upTo,indicator,not_le.mpr hz]
    exact indicator_of_notMem h _
  have hm : Measurable[ξ.F t] (fun ω => liminf (fun n => K n ω) atTop) := by
    let : MeasurableSpace Ω := ξ.F t
    exact Measurable.liminf hmK
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (hm hA) (μ := P)
  apply EventuallyEq.preimage
  filter_upwards [(hx.value t).stabilizes hk] with ω hω
  exact (tendsto_const_nhds.congr' (EventuallyEq.symm hω)).liminf_eq.symm

theorem IsProcess.indistinguishable (hx : W.IsProcess H X) (hy : W.IsProcess H Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [hr,hs,ae_all_iff.mpr (fun j => hx.unique hy (denseSeq ℝ≥0 j))]
    with ω hω hω' he
  intro t
  apply tendsto_nhds_unique_of_frequently_eq (hω t).tendsto (hω' t).tendsto
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
  exact ⟨_, hsub hj, he j⟩

theorem LocallyFiniteEnergy.stopAt (he : LocallyFiniteEnergy H P) (τ : Ω → WithTop ℝ≥0) :
    LocallyFiniteEnergy (Noise.stopAt τ H) P := by
  intro t
  filter_upwards [he t] with ω hω
  refine ne_top_of_le_ne_top hω (pathEnergy_mono (fun z => ?_) ω)
  unfold upTo
  by_cases hz : 0 < z.1.1 ∧ z.1.1 ≤ (t : ℝ)
  · simp only [indicator,mem_ofPred_eq,hz]
    exact abs_indicator_le _ _ _
  · simp [indicator,hz]

theorem IsProcess.stopped_countable (hx : W.IsProcess H X)
    (hτ : IsStoppingTime ξ.F τ) (hc : (range τ).Countable) :
    W.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  have hp := hx.predictable.stopAt hτ
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨I,hi⟩ := W.exists_local (hp.upTo t) (hx.finite.stopAt τ t)
  apply hi.congr
  have he : ∀ᵐ ω ∂P, ∀ i ∈ capTime t '' range τ, capTime t (τ ω) = i → I ω = X i ω := by
    rw [ae_ball_iff (hc.image _)]
    intro i _
    filter_upwards [hi.locality (hx.value i)] with ω hω
    intro h
    apply hω
    subst i
    exact ae_of_all _ fun y => upTo_stopAt t τ H y ω
  filter_upwards [he] with ω hω
  exact hω _ ⟨τ ω,mem_range_self _,rfl⟩ rfl

/-- Arbitrary stopping times, possibly infinite. Right continuity identifies
the evaluations of the upper finite grids with the stopped process. -/
theorem IsProcess.stopped (hx : W.IsProcess H X) (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  let a := denseSeq ℝ≥0
  have ha := denseRange_denseSeq ℝ≥0
  have hu (n) := hx.stopped_countable (upper_stopping a hτ n) (upper_finite a τ n).countable
  have hp := hx.predictable.stopAt hτ
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨I,hi⟩ := W.exists_local (hp.upTo t) (hx.finite.stopAt τ t)
  have hl := hi.tendsto_of_dominated (fun j => (hu j).value t) (hx.predictable.upTo t)
    (hx.finite t) (fun j z => by
      obtain ⟨y,ω⟩ := z
      rw [abs_sub_comm,upTo_stopAt,upTo_stopAt]
      exact abs_cutoff_sub_le t _ (capTime_le t _) _ (capTime_mono t (le_upper a _ j)) H _)
    (fun z => by
      have h := cutoff_sub_tendsto ha t τ H z
      simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using
        h.add_const (upTo t (stopAt τ H) z))
  obtain ⟨k,hk,hsub⟩ := hl.exists_seq_tendsto_ae
  apply hi.congr
  filter_upwards [hr,hsub] with ω hω hlo
  have hr' := continuousWithinAt_Ioi_iff_Ici.mp (hω (capTime t (τ ω)))
  exact tendsto_nhds_unique hlo (hr'.tendsto.comp
    ((upper_tendsto a ha (τ ω) t).comp hk.tendsto_atTop))

end LevyIntegration.Noise.GaussianWhite
