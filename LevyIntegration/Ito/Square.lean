module

public import LevyIntegration.Ito.Passage

@[expose] public section

/-! # Itô formula for a compensated L² marked integral

The integrand may have infinite first moment. The statement applies to
any adapted càdlàg version of the driver and any version of the linear
integral at the specified terminal time.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

/-- Transfer the common cutoff approximation and jump identification
to an arbitrary right-continuous representative. -/
theorem RealPredictable.marked_approximation (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => M t ω)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, M 0 ω = 0 ∧ IsCadlag (fun t => M t ω) ∧
      (∀ t : ℝ≥0, Tendsto (fun s => M s ω) (𝓝[<] t)
        (𝓝 (M t ω - sliceValue (ξ.N ω) (R ω) t))) ∧
      ∀ b : ℝ≥0, TendstoUniformlyOn (fun n t => ξ.markCutoff R (k n) t ω)
        (fun t => M t ω) atTop (Iic b) := by
  obtain ⟨Y,hY,_,hp,k,hk,hu⟩ := hR.exists_marked_process hf
  have he (t : ℝ≥0) := (hM t).ae_eq (hY t) (hR.markUpTo t) (markUpTo_second t hf)
  refine ⟨k,hk,?_⟩
  filter_upwards [hr,hp,hu,ae_all_iff.mpr fun j => he (denseSeq ℝ≥0 j)] with ω hω hy h hd
  have eq (t) : M t ω = Y t ω := by
    apply tendsto_nhds_unique_of_frequently_eq (hω t).tendsto (hy.2.1.isRightContinuous t).tendsto
    apply frequently_iff.mpr
    intro U hU
    obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < s from hs)
    exact ⟨_, hsub hj, hd j⟩
  simp only [eq]
  refine ⟨hy.1,hy.2.1,hy.2.2,fun b => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact (h n).mono (Iic_subset_Iio.mpr hn)

set_option maxHeartbeats 600000 in
/-- Time-dependent scalar Itô formula for a compensated Poisson integral
under a second moment alone. The correction is an unconditional sum. -/
theorem RealPredictable.ito_L2 (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t))
    (ha : Adapted ξ.F M) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => M t ω))
    {T : ℝ} (hT : 0 < T) (V : WindowItoTest T) (hq : V.LocallyQuadratic)
    {I : Ω → ℝ} (hi : ξ.CompensatedL2 (V.linear M R) I) :
    ∀ᵐ ω ∂P,
      let X := fun t => M t ω
      HasSum (fun s : ℝ => V.remainder s (Function.leftLim X s.toNNReal)
        (pathJump X T.toNNReal s))
        (V.v T (X T.toNNReal) - V.v 0 (X 0) -
          (∫ s in Ioc 0 T, V.vs s (Function.leftLim X s.toNNReal)) - I ω) := by
  obtain ⟨k,hk,hp⟩ := hR.marked_approximation hf hM hr
  let Y := fun n => ξ.markCutoff R (k n)
  have h1 n := retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) (k n) hf
  have hu n := hR.truncate (k n)
  have hs n := (hu n).integrable_sample (h1 n)
  have hx : ∀ n, Adapted ξ.F (Y n) := fun n => (hu n).centered_adapted (hs n)
  have hj : ∀ᵐ ω ∂P, ∀ n, ∀ t : ℝ≥0, Tendsto (fun s => Y n s ω) (𝓝[<] t)
      (𝓝 (Y n t ω - above (k n) (sliceValue (ξ.N ω) (R ω) t))) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [ξ.ae_simpleSample, hs n, (hu n).integrable_path (h1 n)] with ω h hω hμ
    intro t
    rw [← h.slice_transform (R ω) (above (k n)) (by simp [above])]
    exact centered_left hμ hω t
  have hl : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun n => leftEval (Y n) t ω) atTop (𝓝 (leftEval M t ω)) := by
    filter_upwards [hp,hj] with ω hm hy
    intro t ht
    simp only [leftEval_eq_of_tendsto ht (hm.2.2.1 t),
      fun n => leftEval_eq_of_tendsto ht (hy n t)]
    apply ((hm.2.2.2 t).tendsto_at self_mem_Iic).sub
    exact tendsto_const_nhds.congr' ((hk.tendsto_atTop.eventually
      (eventually_above _)).mono fun _ he => he.symm)
  obtain ⟨l,hmono,hlim⟩ := (V.linear_limit hR hf ha hx hk hl hi).exists_seq_tendsto_ae
  have h2 : ∀ᵐ ω ∂P, Integrable (fun a => R ω a ^ 2) (ξ.N ω) := by
    apply (hR.realtest (f := fun x => x ^ 2) (by fun_prop)).integrable_sample
    simpa only [eNorm_pow, ENNReal.rpow_two] using hf
  filter_upwards [hp,hj,hl,hlim,ξ.ae_simpleSample,h2,
    ae_all_iff.mpr fun n => (hu n).ito_centered (h1 n)] with ω hm hy hleft hI h hsq he
  intro X
  let u := sliceValue (ξ.N ω) (R ω)
  have hsums : Summable (fun s => u s ^ 2) :=
    (h.hasSum_slices (R ω) (fun _ x => x ^ 2) (by simp) hsq).summable
  obtain ⟨hsum,htsum⟩ := V.jump_limit hq hk hsums hm.2.1 hm.2.2.1 hy
    (hm.2.2.2 T.toNNReal) hleft
  have hv (s : ℝ) (hs' : s ∈ Icc 0 T) (t : ℝ≥0) :
      Tendsto (fun n => V.v s (Y n t ω)) atTop (𝓝 (V.v s (M t ω))) :=
    (V.deriv_x s hs' _).continuousAt.tendsto.comp ((hm.2.2.2 t).tendsto_at self_mem_Iic)
  have hend := (((hv T ⟨hT.le,le_rfl⟩ T.toNNReal).sub
    (hv 0 ⟨le_rfl,hT.le⟩ 0)).sub (V.time_limit hx hleft)).comp hmono.tendsto_atTop
  have heq := tendsto_nhds_unique_of_eventuallyEq (htsum.comp hmono.tendsto_atTop)
    (hend.sub hI) (Eventually.of_forall fun i => by
      have hh := (he (l i) T hT V).tsum_eq
      have hslice (s : ℝ) : sliceValue (ξ.N ω) (retain R (k (l i)) ω) s =
          above (k (l i)) (u s) :=
        h.slice_transform (R ω) (above (k (l i))) (by simp [above]) s
      simp only [hslice] at hh
      exact hh)
  have ht : (∫ s in Ioc 0 T, V.vs s (Function.leftLim X s.toNNReal)) =
      ∫ s in Ioc 0 T, V.vs s (leftEval M s.toNNReal ω) :=
    setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs' => by
      rw [leftEval_eq_leftLim hm.2.1 (Real.toNNReal_pos.mpr hs'.1)])
  rw [ht]
  apply (heq ▸ hsum.hasSum : HasSum (fun s : ℝ => V.remainder s
    (leftEval M s.toNNReal ω) (u s)) _).congr_fun
  intro s
  by_cases hmem : s ∈ Ioc 0 T
  · have ht' := Real.toNNReal_pos.mpr hmem.1
    have he' : Function.leftLim X s.toNNReal = leftEval M s.toNNReal ω :=
      (leftEval_eq_leftLim hm.2.1 ht').symm
    rw [pathJump, Real.coe_toNNReal _ hT.le, ite_eq_left hmem, he',
      leftEval_eq_of_tendsto ht' (hm.2.2.1 _), Real.coe_toNNReal _ hmem.1.le]
    dsimp only [X,u]
    rw [sub_sub_cancel]
  · simp [WindowItoTest.remainder,hmem]

end LevyIntegration.Noise
