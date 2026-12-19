module

public import LevyIntegration.Process.CutoffPaths
public import LevyIntegration.Process.Integral
public import LevyIntegration.Process.Uniform
public import LevyIntegration.Process.Ucp

@[expose] public section

/-!
# The càdlàg integral process

A single subsequence of the cutoff processes converges almost surely
uniformly on every bounded interval. On the exceptional set use the zero
path. Completeness makes each representative adapted. Right continuity
then strengthens uniqueness at each fixed time to indistinguishability.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ}

/-- Right-continuous integral processes coincide simultaneously at all times. -/
theorem IsIntegralProcess.indistinguishable (hX : ξ.IsIntegralProcess H X)
    (hY : ξ.IsIntegralProcess H Y) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [hr, hs, ae_all_iff.mpr (fun j => hX.unique hY (denseSeq ℝ≥0 j))]
    with ω hω hω' he
  intro t
  apply tendsto_nhds_unique_of_frequently_eq (hω t).tendsto (hω' t).tendsto
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
  exact ⟨_, hsub hj, he j⟩

/-- There is a single adapted càdlàg integral process on the whole time axis.
Along one deterministic subsequence the cutoffs converge to it almost surely
uniformly on each bounded time interval. -/
theorem LocallyAdmissible.exists_cadlag_limit (ha : ξ.LocallyAdmissible H)
    (hH : ξ.Predictable H) :
    ∃ X, ξ.IsIntegralProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, IsCadlag fun t => X t ω) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ n : ℕ,
        TendstoUniformlyOn (fun j t => ξ.approx (upTo t H) (k j) ω) (fun t => X t ω)
          atTop (Iio (n:ℝ≥0)) := by
  classical
  let _ := ξ.isProbability
  obtain ⟨k,hk,Y,hY⟩ := exists_uniform_subseq
    (fun j t => ξ.approx (upTo t H) j) (ha.cutoff_ucp hH)
  let A := {ω | IsCadlag (fun t => Y t ω)}
  have hA : ∀ᵐ ω ∂P, ω ∈ A := by
    filter_upwards [ha.approx_cadlag hH,hY] with ω hω hlim
    have h := cadlag_of_local_uniform _ _ (fun j => hω (k j)) hlim
    exact ⟨fun t => (h t).1.mono Ioi_subset_Ici_self, fun t => (h t).2⟩
  let X := fun t => A.indicator (Y t)
  have hlim : ∀ᵐ ω ∂P, ∀ n : ℕ,
      TendstoUniformlyOn (fun j t => ξ.approx (upTo t H) (k j) ω) (fun t => X t ω)
        atTop (Iio (n:ℝ≥0)) := by
    filter_upwards [hA,hY] with ω hω hlim
    simpa only [X, indicator_of_mem hω] using hlim
  have hi : ξ.IsIntegralProcess H X := by
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨I,hI⟩ := integral_exists (hH.upTo t) (ha t)
    obtain ⟨js, hjs, hjs'⟩ := (hI.2.comp hk.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨hI.1, hI.2.congr (fun _ => EventuallyEq.rfl) ?_⟩
    filter_upwards [hlim,hjs'] with ω hu hv
    exact tendsto_nhds_unique hv (((hu n).tendsto_at hn).comp hjs.tendsto_atTop)
  refine ⟨X,hi,hi.adapted hH,?_,k,hk,hlim⟩
  intro ω
  by_cases h : ω ∈ A
  · simp only [X, indicator_of_mem h]
    exact h
  · simp only [X, indicator_of_notMem h]
    exact IsCadlag.const

/-- Cutting the time argument at a fixed value preserves right continuity. -/
theorem rightContinuous_capTime {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f)
    (r : WithTop ℝ≥0) : IsRightContinuous (fun t => f (capTime t r)) := by
  cases r with
  | top =>
    have he (t : ℝ≥0) : capTime t ⊤ = t := by
      apply WithTop.coe_eq_coe.mp
      rw [capTime_coe, min_eq_left le_top]
    simpa only [he] using hf
  | coe r =>
    have he (t : ℝ≥0) : capTime t r = min t r := by
      apply WithTop.coe_eq_coe.mp
      rw [capTime_coe, WithTop.coe_min]
    simp only [he]
    intro t
    apply continuousWithinAt_Ioi_iff_Ici.mpr
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hf (min t r))).comp
      (f := fun s => min s r)
      (continuous_id.min continuous_const).continuousWithinAt (fun _ hs => min_le_min hs le_rfl)

/-- For any right-continuous versions, the stopped integral and the integral
of the stopped field agree almost surely at every time simultaneously. -/
theorem IsIntegralProcess.stopped_indistinguishable {τ : Ω → WithTop ℝ≥0}
    (hX : ξ.IsIntegralProcess H X) (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ)
    (hY : ξ.IsIntegralProcess (stopAt τ H) Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess X τ t ω = Y t ω := by
  refine (hX.stopped hH hτ hr).indistinguishable hY ?_ hs
  filter_upwards [hr] with ω hω
  exact rightContinuous_capTime hω (τ ω)

/-- Every predictable, locally admissible field has an adapted integral process
whose paths are càdlàg, including on the exceptional set. -/
theorem LocallyAdmissible.exists_cadlag (ha : ξ.LocallyAdmissible H) (hH : ξ.Predictable H) :
    ∃ X, ξ.IsIntegralProcess H X ∧ Adapted ξ.F X ∧ ∀ ω, IsCadlag (fun t => X t ω) := by
  obtain ⟨X,hX,had,hc,_⟩ := ha.exists_cadlag_limit hH
  exact ⟨X,hX,had,hc⟩

/-- The same choice of integral process works for every stopping time. -/
theorem LocallyAdmissible.exists_cadlag_stopped (ha : ξ.LocallyAdmissible H)
    (hH : ξ.Predictable H) :
    ∃ X, ξ.IsIntegralProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, IsCadlag fun t => X t ω) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
        ξ.IsIntegralProcess (Noise.stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨X,hX,had,hc⟩ := ha.exists_cadlag hH
  exact ⟨X,hX,had,hc, fun τ hτ => hX.stopped hH hτ
    (Eventually.of_forall fun ω => (hc ω).isRightContinuous)⟩

end LevyIntegration.Noise
