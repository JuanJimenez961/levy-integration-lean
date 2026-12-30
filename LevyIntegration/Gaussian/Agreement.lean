module

public import LevyIntegration.Gaussian.Necessity
public import LevyIntegration.Gaussian.CellLocal

@[expose] public section

/-! # Sharp energy stopping and agreement on individual paths

A clock bounded by a level up to and including the endpoint gives
the same bound on the retained mass, even at level zero. Applying
this to a difference gives locality on arbitrary events.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

omit m in
theorem mass_through_le (F : ST d × Ω → ℝ≥0∞) (ω : Ω) (a : ℝ≥0∞) :
    (∫⁻ y in {y | LevyIntegration.past F y.1 ω ≤ a}, F (y,ω) ∂base d) ≤ a := by
  let S := {r : ℝ | LevyIntegration.past F r ω ≤ a}
  obtain ⟨D,hD,hc,hd⟩ := exists_countable_subset_mem_closure_inter_Ici S
  let _ := hc.to_subtype
  let E := fun r : D => {y : ST d | y.1 ≤ r.val}
  have hsub : {y : ST d | LevyIntegration.past F y.1 ω ≤ a} ⊆ ⋃ r, E r := by
    intro y hy
    obtain ⟨r,_,hr,hle⟩ := mem_closure_iff.mp (hd y.1 hy) univ isOpen_univ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,hle⟩
  have hdir : Directed (· ⊆ ·) E := by
    intro i j
    rcases le_total i.val j.val with h|h
    · exact ⟨j,fun _ hy => le_trans hy h,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,fun _ hy => le_trans hy h⟩
  refine (lintegral_mono_set hsub).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun r => le_trans ?_ (show LevyIntegration.past F r.val ω ≤ a from hD r.property)
  have ht : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ r.val := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have he : E r =ᵐ[base d] {y | y.1 < r.val} := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with y hy
    exact ⟨fun h => lt_of_le_of_ne h hy, fun h => le_of_lt h⟩
  rw [Measure.restrict_congr_set he]
  exact le_rfl

theorem pathEnergy_stopped_le (hp : ξ.Predictable H) (ω : Ω) (n : ℕ) :
    pathEnergy ((stopRegion H n).indicator H) ω ≤ n := by
  let S := {y | (y,ω) ∈ stopRegion H n}
  have hm : MeasurableSet S := (predictable_stopRegion hp n).measurable.preimage
    (measurable_id.prodMk measurable_const)
  refine le_trans ?_ (mass_through_le (energyDensity H) ω n)
  change _ ≤ ∫⁻ y in S, energyDensity H (y,ω) ∂base d
  rw [← lintegral_indicator hm]
  refine lintegral_mono fun y => ?_
  by_cases hy : (y,ω) ∈ stopRegion H n
  · rw [indicator_of_mem (show y ∈ S from hy),energyDensity,indicator_of_mem hy]
    exact le_rfl
  · rw [indicator_of_notMem (show y ∉ S from hy),energyDensity,indicator_of_notMem hy]
    simp

/-- No integrability hypothesis is needed on the field being stopped. -/
theorem stopped_square (hp : ξ.Predictable H) (n : ℕ) :
    fieldEnergy ((stopRegion H n).indicator H) P ≠ ∞ := by
  let _ := ξ.isProbability
  exact ne_top_of_le_ne_top (by simp : (∫⁻ _ : Ω, (n:ℝ≥0∞) ∂P) ≠ ∞)
    (lintegral_mono fun ω => pathEnergy_stopped_le hp ω n)

theorem pathEnergy_ne_top_iff (hp : ξ.Predictable H) (ω : Ω) :
    pathEnergy H ω ≠ ∞ ↔ MemLp (fun y => H (y,ω)) 2 (base d) := by
  have hm : AEStronglyMeasurable (fun y => H (y,ω)) (base d) :=
    (hp.measurable.comp measurable_prodMk_right).aestronglyMeasurable
  rw [← lt_top_iff_ne_top]
  change _ ↔ eLpNorm (fun y => H (y,ω)) 2 (base d) < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat]
  rfl

theorem Integral.congr (hi : W.Integral H I) (he : I =ᵐ[P] J) : W.Integral H J := by
  obtain ⟨hp,x,hx,hy⟩ := hi
  exact ⟨hp,x,hx,he.symm.trans hy⟩

theorem integral_zero (W : ξ.GaussianWhite) : W.Integral 0 0 := by
  refine ⟨⟨measurable_const,measurable_const⟩,0,(Lp.coeFn_zero _ _ _).symm,?_⟩
  rw [map_zero]
  exact (Lp.coeFn_zero _ _ _).symm

theorem Integral.add (hi : W.Integral H I) (hj : W.Integral G J) :
    W.Integral (H+G) (I+J) := by
  simpa using hi.sub ((integral_zero W).sub hj)

theorem Integral.zero_on (hi : W.Integral H I) :
    ∀ᵐ ω ∂P, pathEnergy H ω = 0 → I ω = 0 := by
  have hp := hi.1
  obtain ⟨Z,hZ⟩ := W.exists_integral ((predictable_stopRegion hp 0).indicator hp)
    (stopped_square hp 0)
  have he : fieldEnergy ((stopRegion H 0).indicator H) P = 0 := by
    apply le_zero_iff.mp
    refine le_trans (lintegral_mono fun ω => pathEnergy_stopped_le hp ω 0) ?_
    simp
  let _ := ξ.isProbability
  have hz : Z =ᵐ[P] 0 := by
    rw [← eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0),hZ.isometry,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hZ.1.measurable.aestronglyMeasurable,ENNReal.toReal_ofNat,← fieldEnergy_prod hZ.1.measurable,
        he,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
  filter_upwards [hi.stopped_eq hp 0 hZ,hz] with ω h hω
  exact fun h0 => (h (by simp [h0])).trans hω

theorem Integral.locality (hi : W.Integral H I) (hj : W.Integral G J) :
    ∀ᵐ ω ∂P, (∀ᵐ y ∂base d, H (y,ω) = G (y,ω)) → I ω = J ω := by
  filter_upwards [(hi.sub hj).zero_on] with ω hω
  intro he
  apply sub_eq_zero.mp
  apply hω
  refine (lintegral_congr_ae ?_).trans (lintegral_zero (μ := base d))
  filter_upwards [he] with y hy
  simp [energyDensity,hy]

theorem LocalIntegral.congr (hi : W.LocalIntegral H I) (he : I =ᵐ[P] J) :
    W.LocalIntegral H J := by
  refine ⟨hi.predictable,hi.finite,fun n K hK => ?_⟩
  filter_upwards [he,hi.agrees n K hK] with ω h h'
  exact fun hω => h.symm.trans (h' hω)

theorem exists_local (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) : ∃ I, W.LocalIntegral H I := by
  obtain ⟨I,hI⟩ := W.extension_of_finite_pathEnergy hp he
  exact ⟨I,(W.daniell_iff_local hp).mp hI⟩

/-- On every path outside a common exceptional set for the two fields,
agreement almost everywhere in space and time implies equality of their values. -/
theorem LocalIntegral.locality (hi : W.LocalIntegral H I) (hj : W.LocalIntegral G J) :
    ∀ᵐ ω ∂P, (∀ᵐ y ∂base d, H (y,ω) = G (y,ω)) → I ω = J ω := by
  choose X hx using fun n => W.exists_integral
    ((predictable_stopRegion hi.predictable n).indicator hi.predictable)
    (stopped_square hi.predictable n)
  choose Y hy using fun n => W.exists_integral
    ((predictable_stopRegion hj.predictable n).indicator hj.predictable)
    (stopped_square hj.predictable n)
  filter_upwards [hi.finite,hj.finite,hi.stabilizes hx,hj.stabilizes hy,
    ae_all_iff.mpr fun n => (hx n).locality (hy n)] with ω h1 h2 h3 h4 h5
  intro he
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (max_ne_top h1 h2)
  obtain ⟨k,ha,hb,hc⟩ := (h3.and (h4.and (eventually_ge_atTop n))).exists
  rw [← ha,← hb]
  apply h5 k
  have hs := hn.le.trans (Nat.cast_le.mpr hc)
  filter_upwards [he] with y hy
  rw [indicator_of_mem (mem_stopRegion (le_of_max_le_left hs) y),
    indicator_of_mem (mem_stopRegion (le_of_max_le_right hs) y),hy]

end LevyIntegration.Noise.GaussianWhite
