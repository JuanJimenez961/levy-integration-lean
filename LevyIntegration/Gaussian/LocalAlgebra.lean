module

public import LevyIntegration.Gaussian.Agreement
public import LevyIntegration.Gaussian.MixedAdditive
import all LevyIntegration.Algebra.Integral

@[expose] public section

/-! # Algebra and dominated convergence at almost surely finite energy -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

theorem LocalIntegral.aemeasurable (hi : W.LocalIntegral H I) : AEMeasurable I P := by
  obtain ⟨F,X,hF,hX,_,hl⟩ := hi.extension
  exact hl.aemeasurable (fun n => W.rule.measurable (hF n) (hX n))

/-- A sequence which agrees exactly on each sample path for large indices
identifies the local integral. The agreement need not be uniform in the path. -/
theorem local_of_eventually (hp : ξ.Predictable H) (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞)
    {F : ℕ → Field d Ω} {X : ℕ → Ω → ℝ} (hx : ∀ n, W.Integral (F n) (X n))
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = I ω ∧ ∀ y, F n (y,ω) = H (y,ω)) :
    W.LocalIntegral H I := by
  obtain ⟨J,hj⟩ := W.exists_local hp he
  apply hj.congr
  filter_upwards [h,ae_all_iff.mpr fun n => (hx n).localIntegral.locality hj] with ω heq ha
  obtain ⟨n,hn,hy⟩ := heq.exists
  exact (ha n (ae_of_all _ hy)).symm.trans hn

theorem LocalIntegral.approx (hi : W.LocalIntegral H I) :
    ∃ (F : ℕ → Field d Ω) (X : ℕ → Ω → ℝ), (∀ n, W.Integral (F n) (X n)) ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = I ω ∧ ∀ y, F n (y,ω) = H (y,ω) := by
  choose X hx using fun n => W.exists_integral
    ((predictable_stopRegion hi.predictable n).indicator hi.predictable)
    (stopped_square hi.predictable n)
  refine ⟨_,X,hx,?_⟩
  filter_upwards [hi.finite,hi.stabilizes hx] with ω hf ha
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [ha,eventually_ge_atTop m] with n hn hmn
  exact ⟨hn,fun y => indicator_of_mem (mem_stopRegion (hm.le.trans (Nat.cast_le.mpr hmn)) y) _⟩

theorem LocalIntegral.sub (hi : W.LocalIntegral H I) (hj : W.LocalIntegral G J) :
    W.LocalIntegral (H-G) (I-J) := by
  obtain ⟨U,X,hX,hx⟩ := hi.approx
  obtain ⟨V,Y,hY,hy⟩ := hj.approx
  have hp := hi.predictable.sub hj.predictable
  refine local_of_eventually hp ?_ (fun n => (hX n).sub (hY n)) ?_
  · filter_upwards [hi.finite,hj.finite] with ω ha hb
    exact (pathEnergy_ne_top_iff hp ω).mpr
      (((pathEnergy_ne_top_iff hi.predictable ω).mp ha).sub
        ((pathEnergy_ne_top_iff hj.predictable ω).mp hb))
  filter_upwards [hx,hy] with ω hu hv
  filter_upwards [hu,hv] with n h1 h2
  exact ⟨congrArg₂ (· - ·) h1.1 h2.1,fun y => congrArg₂ (· - ·) (h1.2 y) (h2.2 y)⟩

theorem LocalIntegral.add (hi : W.LocalIntegral H I) (hj : W.LocalIntegral G J) :
    W.LocalIntegral (H+G) (I+J) := by
  simpa using hi.sub ((integral_zero W).localIntegral.sub hj)

theorem LocalIntegral.smul (hi : W.LocalIntegral H I) (c : ℝ) :
    W.LocalIntegral (c • H) (c • I) := by
  obtain ⟨U,X,hX,hx⟩ := hi.approx
  have hp := hi.predictable.smul c
  refine local_of_eventually hp ?_ (fun n => (hX n).smul c) ?_
  · filter_upwards [hi.finite] with ω ha
    exact (pathEnergy_ne_top_iff hp ω).mpr
      (((pathEnergy_ne_top_iff hi.predictable ω).mp ha).const_smul c)
  filter_upwards [hx] with ω hu
  filter_upwards [hu] with n h
  exact ⟨congrArg (c * ·) h.1,fun y => congrArg (c * ·) (h.2 y)⟩

theorem LocalIntegral.finset_sum {ι : Type*} {F : ι → Field d Ω} {X : ι → Ω → ℝ}
    (s : Finset ι) (h : ∀ i, W.LocalIntegral (F i) (X i)) :
    W.LocalIntegral (∑ i ∈ s, F i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integral_zero W).localIntegral
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

/-- The simple-test supremum controls every local integral. -/
theorem LocalIntegral.mean_bound (hi : W.LocalIntegral H I) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ W.rule.mean H := by
  let _ := ξ.isProbability
  obtain ⟨S,hS,hb,he,ht⟩ := ξ.simple_dominated hi.predictable
  choose X hx using fun j => W.exists_integral (hS j).1 (hS j).finite_energy
  obtain ⟨hm,Y,hy⟩ := W.local_approximation hi.predictable hi.finite hS he ht hx
  have hY : W.rule.Extension H Y := by
    refine ⟨S,X,hS,hx,?_,hy⟩
    simpa only [fun n => W.rule.outerMean_eq (hi.predictable.sub (hS n).1)] using hm
  obtain ⟨φ,_,hφ⟩ := (hy.congr_right (hY.unique hi.extension hi.predictable)).exists_seq_tendsto_ae
  let K := fun j ω => min 1 ‖X (φ j) ω‖ₑ
  have hK : ∀ j, AEMeasurable (K j) P := fun j => aemeasurable_const.min
    (hx _).memLp.aestronglyMeasurable.aemeasurable.eNorm
  calc
    _ = ∫⁻ ω, liminf (fun j => K j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hφ] with ω hω
      exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, K j ω ∂P) atTop := lintegral_liminf_le' hK
    _ ≤ W.rule.mean H := by
      refine liminf_le_of_frequently_le (Frequently.of_forall fun j => ?_)
      exact le_iSup_of_le (S (φ j)) (le_iSup_of_le (hS (φ j)) (le_iSup_of_le (hb (φ j))
        (le_iSup_of_le (X (φ j)) (le_iSup_of_le (hx (φ j)) le_rfl))))

theorem LocalIntegral.tendsto_of_mean {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hi : W.LocalIntegral H I) (hk : ∀ n, W.LocalIntegral (F n) (K n))
    (hm : Tendsto (fun n => W.rule.mean (H - F n)) atTop (𝓝 0)) :
    TendstoInMeasure P K atTop I := by
  have hl := in_measure_of_mean (fun n => (hi.sub (hk n)).aemeasurable)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => bot_le)
      (fun n => (hi.sub (hk n)).mean_bound))
  rw [tendstoInMeasure_iff_norm] at hl ⊢
  intro ε hε
  simpa only [Pi.sub_apply,sub_zero,norm_sub_rev (I _) (K _ _)] using hl ε hε

theorem LocalIntegral.tendsto_of_dominated {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hi : W.LocalIntegral H I) (hk : ∀ n, W.LocalIntegral (F n) (K n))
    (hg : ξ.Predictable G) (he : ∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞)
    (hb : ∀ n z, |H z - F n z| ≤ |G z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    TendstoInMeasure P K atTop I := by
  refine hi.tendsto_of_mean hk (W.local_mean_limit hg he
    (fun n => hi.predictable.sub (hk n).predictable) hb ?_)
  intro z
  simpa only [Pi.sub_apply,sub_self] using (tendsto_const_nhds (x := H z)).sub (ht z)

theorem LocalIntegral.countably_additive {B : ℕ → Set (ST d × Ω)} {K : ℕ → Ω → ℝ}
    (hd : Pairwise (Function.onFun Disjoint B))
    (hi : W.LocalIntegral ((⋃ j, B j).indicator H) I)
    (hk : ∀ j, W.LocalIntegral ((B j).indicator H) (K j)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I :=
  hi.tendsto_of_dominated (fun n => LocalIntegral.finset_sum (Finset.range n) hk)
    hi.predictable hi.finite (fun n z => (partial_indicators B H hd z).1 n)
    (fun z => (partial_indicators B H hd z).2)

end LevyIntegration.Noise.GaussianWhite
