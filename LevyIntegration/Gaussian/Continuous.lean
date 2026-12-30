module

public import LevyIntegration.Gaussian.Rectangle
public import LevyIntegration.Gaussian.Closed
public import LevyIntegration.Gaussian.Localization

@[expose] public section

/-! # Continuous Gaussian integrals on the full local energy domain

First close the space of integrands with continuous versions on finite
spatial windows. Then stop by accumulated energy and exhaust space.
The fields need only have finite energy almost surely on each finite
time interval.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

open GaussianConstruction

/-- Dominated convergence in the Gaussian mean allows exceptional paths
and exceptional points of space–time on each remaining path. -/
theorem mean_dominated_ae (W : ξ.GaussianWhite)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞)
    {F : ℕ → Field d Ω} (hf : ∀ n, ξ.Predictable (F n))
    (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, Tendsto (fun n => F n (y,ω)) atTop (𝓝 0)) :
    Tendsto (fun n => W.rule.mean (F n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  apply W.mean_tendsto_of_capped_pathEnergy
  have hω : ∀ᵐ ω ∂P, Tendsto (fun n => pathEnergy (F n) ω) atTop (𝓝 0) := by
    filter_upwards [he,ht] with ω he' ht'
    have hm (n) : Measurable (fun y => energyDensity (F n) (y,ω)) :=
      ((hf n).measurable.comp measurable_prodMk_right).eNorm.pow_const _
    rw [← lintegral_zero (μ := base d)]
    refine tendsto_lintegral_of_dominated_convergence _ hm
      (fun n => ae_of_all _ fun y => ?_) he' ?_
    · apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hb n _)
    filter_upwards [ht'] with y hy
    simpa only [energyDensity,eNorm_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
      using hy.eNorm.ennrpow_const (2:ℝ)
  rw [← lintegral_zero (μ := P)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.min (measurable_pathEnergy (hf n)))
    (fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
  filter_upwards [hω] with ω h
  simpa using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min h

private def continuousSpace (W : ξ.GaussianWhite) : Submodule ℝ (SpaceL2 d P) where
  carrier := {x | ∃ (F : Field d Ω) (X : ℝ≥0 → Ω → ℝ), F =ᵐ[(base d).prod P] x ∧
    W.IsProcess F X ∧ ∀ᵐ ω ∂P, Continuous (fun t => X t ω)}
  zero_mem' := by
    refine ⟨0,0,(Lp.coeFn_zero _ _ _).symm,⟨ξ.simpleField_zero.1,fun t => ?_⟩,
      ae_of_all _ (fun _ => continuous_const)⟩
    simpa [upTo] using W.integral_zero.localIntegral
  add_mem' := by
    rintro x y ⟨F,X,hf,hx,hc⟩ ⟨G,Y,hg,hy,hd⟩
    refine ⟨F+G,X+Y,(hf.add hg).trans (Lp.coeFn_add x y).symm,hx.add hy,?_⟩
    filter_upwards [hc,hd] with ω h1 h2 using h1.add h2
  smul_mem' := by
    rintro c x ⟨F,X,hf,hx,hc⟩
    refine ⟨c • F,c • X,(hf.const_smul c).trans (Lp.coeFn_smul c x).symm,hx.smul c,?_⟩
    filter_upwards [hc] with ω h using continuous_const.mul h

private theorem continuous_window (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : fieldEnergy H P ≠ ∞) {D : Set (Space d)} (hd : MeasurableSet D)
    (hf : volume D ≠ ∞) (hs : ∀ z, z.1.2 ∉ D → H z = 0) :
    ∃ X, W.IsProcess H X ∧ ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
  let _ := ξ.isProbability
  have hm := (fieldEnergy_ne_top_iff hp.measurable).mp he
  let x : ξ.predictableL2 := ⟨hm.toLp H,H,hp,hm.coeFn_toLp.symm⟩
  have hxe : H =ᵐ[(base d).prod P] x.val := hm.coeFn_toLp.symm
  have hx : x.val ∈ closure (W.continuousSpace : Set (SpaceL2 d P)) := by
    refine predictable_density (hd.preimage measurable_snd)
      W.continuousSpace.topologicalClosure W.continuousSpace.isClosed_topologicalClosure ?_ x ?_
    · intro s A S hA hS hn hsub ht
      obtain ⟨Y,hy,hc⟩ := W.continuous_rectangle hA hS hn ht hf (fun _ h => hsub h)
      have hfin : (base d).prod P (S ×ˢ A) ≠ ∞ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top hn (measure_ne_top _ _)
      let z := indicatorConstLp 2 (hS.prod (ξ.F.le _ _ hA)) hfin (1:ℝ)
      have hze : ⇑z =ᵐ[(base d).prod P] (S ×ˢ A).indicator (fun _ => (1:ℝ)) :=
        indicatorConstLp_coeFn
      exact ⟨z,W.continuousSpace.le_topologicalClosure
        (show z ∈ W.continuousSpace from ⟨_,Y,hze.symm,hy,hc⟩),hze⟩
    filter_upwards [hxe] with z hz
    exact fun h => hz.symm.trans (hs z h)
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hx
  choose F Z hz hZ hc using (show ∀ j, ∃ (F : Field d Ω) (X : ℝ≥0 → Ω → ℝ),
    F =ᵐ[(base d).prod P] u j ∧ W.IsProcess F X ∧
      ∀ᵐ ω ∂P, Continuous (fun t => X t ω) from hu)
  have he' : LocallyFiniteEnergy H P := fun t =>
    (ae_lt_top (measurable_pathEnergy (hp.upTo t)) (indicator_energy he)).mono fun _ h => h.ne
  have hn : Tendsto (fun j => eLpNorm (H - F j) 2 ((base d).prod P)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := x.val)).sub hl).eNorm
    rw [sub_self,eNorm_zero] at h
    refine h.congr fun j => ?_
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (hxe.sub (hz j)).symm)
  have hu' (t) : Tendsto (fun j => W.rule.mean (upTo t (H-F j))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
      (fun _ => bot_le) (fun j => (W.mean_le _).trans ?_)
    exact eLpNorm_mono_ae ((hp.sub (hZ j).predictable).upTo t).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => abs_indicator_le _ _ _)
  obtain ⟨X,hX,hcont,_⟩ := continuous_of_limit hp he' hZ hc hu'
  exact ⟨X,hX,hcont⟩

/-- Existence on all of space and every bounded time interval. -/
theorem continuous_ae (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) :
    ∃ X, W.IsProcess H X ∧ ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
  let D := spanningSets (volume : Measure (Space d))
  let F := fun n => (Prod.fst ⁻¹' (Prod.snd ⁻¹' D n)).indicator ((stopRegion H n).indicator H)
  have hd : ∀ n, MeasurableSet (D n) := measurableSet_spanningSets _
  have hf n : ξ.Predictable (F n) :=
    (ξ.predictableRegion_of_measurable ((hd n).preimage measurable_snd)).indicator
      ((predictable_stopRegion hp n).indicator hp)
  choose Z hZ hc using fun n => W.continuous_window (hf n)
    (indicator_energy (stopped_square hp n)) (hd n) (measure_spanningSets_lt_top _ n).ne
    (fun z h => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' (Prod.snd ⁻¹' D n) from h) _)
  have hm (t : ℝ≥0) : Tendsto (fun n => W.rule.mean (upTo t (H-F n))) atTop (𝓝 0) := by
    refine W.mean_dominated_ae (he t)
      (fun n => (hp.sub (hf n)).upTo t) ?_ ?_
    · intro n z
      simp only [upTo,indicator,F,Pi.sub_apply]
      split_ifs <;> simp
    filter_upwards [he t] with ω hω
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hω
    apply ae_of_all
    intro y
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show y.2 ∈ ⋃ k, D k by
      rw [show (⋃ k, D k) = univ from iUnion_spanningSets volume]
      exact mem_univ _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j,eventually_ge_atTop k] with n hn hn'
    by_cases h : 0 < y.1 ∧ y.1 ≤ (t:ℝ)
    · have hr : (y,ω) ∈ stopRegion H n := by
        refine (past_mono_time _ ω h.2).trans ?_
        dsimp only
        rw [past_energy]
        exact hj.le.trans (Nat.cast_le.mpr hn)
      have hu : (y,ω) ∈ Prod.fst ⁻¹' (Prod.snd ⁻¹' D n) := spanningSets_mono hn' hk
      simp only [upTo,F,indicator_of_mem hu,indicator_of_mem hr,Pi.sub_apply,
        indicator_of_mem (show (y,ω) ∈ {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)} from h),sub_self]
    simp [upTo,indicator,h]
  obtain ⟨X,hX,hcont,_⟩ := continuous_of_limit hp he hZ hc hm
  exact ⟨X,hX,hcont⟩

end LevyIntegration.Noise.GaussianWhite
