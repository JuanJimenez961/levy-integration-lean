module

public import LevyIntegration.Gaussian.Construction.Graph
public import LevyIntegration.NullTransfer
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

@[expose] public section

/-! # Predictable rectangle density on deterministic windows

The predictable σ-algebra is pulled back from the rectangle π-system
used for compensation. Orthogonality on finite windows extends first to
indicators, then to L², and finally to the entire time-space region.
-/

open MeasureTheory Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianConstruction

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P}

abbrev SpaceL2 (d : ℕ) (P : Measure Ω) := Lp ℝ 2 ((base d).prod P)

private def lift (z : ST d × Ω) : Ω × Mark d := (z.2,z.1,0)

private abbrev pred (ξ : Noise d P) := MeasurableSpace.comap lift (generateFrom ξ.rectangles)

private theorem pred_le (ξ : Noise d P) :
    pred ξ ≤ (inferInstance : MeasurableSpace (ST d × Ω)) := by
  unfold pred
  rw [← measurable_iff_comap_le]
  exact (show Measurable (lift (d:=d) (Ω:=Ω)) by unfold lift; fun_prop).mono le_rfl ξ.rectangles_le

private theorem pred_ae (x : ξ.predictableL2) :
    AEStronglyMeasurable[pred ξ] (⇑x.val) ((base d).prod P) := by
  let _ := ξ.isProbability
  obtain ⟨H,hp,he⟩ := x.property
  let f := fun z : ST d × Ω => H (((z.1.1.toNNReal:ℝ),z.1.2),z.2)
  have hm : Measurable[pred ξ] f :=
    (hp.predictable.comp (ξ.time_measurable.prodMk ξ.spatial_measurable)).comp
      (Measurable.of_comap_le (show pred ξ ≤ pred ξ from le_rfl))
  apply hm.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [he,Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))] with z hz ht
  simpa only [f,Real.coe_toNNReal _ (le_of_lt (show 0 < z.1.1 from ht)), Prod.mk.eta] using hz

private theorem extend_zero {g : Field d Ω} (hg : Integrable g ((base d).prod P))
    (h : ∀ E ∈ ξ.rectangles, (∫ z in lift ⁻¹' E, g z ∂(base d).prod P) = 0)
    {S : Set (ST d × Ω)} (hs : MeasurableSet[pred ξ] S) :
    (∫ z in S, g z ∂(base d).prod P) = 0 := by
  obtain ⟨E,hE,rfl⟩ := measurableSet_comap.mp hs
  have hpre {E} (he : MeasurableSet[generateFrom ξ.rectangles] E) :
      MeasurableSet (lift ⁻¹' E) := pred_le ξ _ (measurableSet_comap.mpr ⟨E,he,rfl⟩)
  clear hs
  induction E, hE using MeasurableSpace.induction_on_inter
      (m := generateFrom ξ.rectangles) rfl ξ.rectangles_inter with
  | empty => simp
  | basic E hE => exact h _ hE
  | compl E hE ih =>
    have hu : univ ∈ ξ.rectangles :=
      ⟨0,univ,univ,MeasurableSet.univ,MeasurableSet.univ,fun _ _ h => h,univ_prod_univ.symm⟩
    rw [preimage_compl, setIntegral_compl (hpre hE) hg,ih,sub_zero]
    simpa using h univ hu
  | iUnion f hd hm ih =>
    rw [preimage_iUnion]
    have hs := hasSum_integral_iUnion (fun n => hpre (hm n))
      (fun _ _ h => (hd h).preimage lift) hg.integrableOn
    exact hs.unique (hasSum_zero.congr_fun ih)

private theorem orthogonal_of_sets (x : ξ.predictableL2) (y : SpaceL2 d P)
    (h : ∀ S, MeasurableSet[pred ξ] S → (∫ z in S, y z ∂(base d).prod P) = 0) :
    inner ℝ x.val y = 0 := by
  refine Lp.induction_stronglyMeasurable (pred_le ξ) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (fun u => inner ℝ u y = 0) ?_ ?_ ?_ x.val (pred_ae x)
  · intro c S hs hS
    rw [Lp.simpleFunc.coe_indicatorConst, L2.inner_indicatorConstLp_eq_setIntegral_inner]
    simp only [Real.inner_apply,integral_const_mul,h S hs,mul_zero]
  · intro _ _ _ _ _ _ _ h₁ h₂
    rw [inner_add_left,h₁,h₂,zero_add]
  · exact (isClosed_eq (continuous_id.inner (continuous_const (y := y))) continuous_const).preimage
      continuous_subtype_val

private theorem window_zero (x : ξ.predictableL2) (y : SpaceL2 d P)
    {D : Set (ST d)} (hm : MeasurableSet D) (hf : base d D ≠ ∞)
    (h : ∀ E ∈ ξ.rectangles,
      (∫ z in lift ⁻¹' E, (D ×ˢ (univ : Set Ω)).indicator (⇑y) z ∂(base d).prod P) = 0) :
    (∫ z in D ×ˢ (univ : Set Ω), x.val z * y z ∂(base d).prod P) = 0 := by
  let _ := ξ.isProbability
  let S := D ×ˢ (univ : Set Ω)
  have hs : MeasurableSet S := hm.prod MeasurableSet.univ
  have hfin : (base d).prod P S ≠ ∞ := by simp [S, Measure.prod_prod,hf]
  have hi := (integrableOn_Lp_of_measure_ne_top y (by norm_num) hfin).integrable_indicator hs
  have hL := (Lp.memLp y).indicator hs.nullMeasurableSet
  have he := orthogonal_of_sets x (hL.toLp _) fun E hE =>
    (setIntegral_congr_ae (pred_le ξ _ hE) (hL.coeFn_toLp.mono fun _ h _ => h)).trans
      (extend_zero hi h hE)
  rw [L2.inner_def] at he
  simp only [Real.inner_apply] at he
  rw [← integral_indicator hs]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hL.coeFn_toLp] with z hz
  rw [hz]
  exact indicator_mul_right _ _ _

/-- A closed subspace containing all predictable rectangles in U contains
every predictable L² field supported in U. -/
theorem predictable_density {U : Set (ST d)} (hu : MeasurableSet U)
    (M : Submodule ℝ (SpaceL2 d P)) (hc : IsClosed (M : Set (SpaceL2 d P)))
    (hb : ∀ (s : ℝ≥0) (A : Set Ω) (B : Set (ST d)),
      MeasurableSet[ξ.F s] A → MeasurableSet B → base d B ≠ ∞ → B ⊆ U →
      (∀ y ∈ B, (s:ℝ) < y.1) → ∃ x ∈ M, ⇑x =ᵐ[(base d).prod P]
        (B ×ˢ A).indicator (fun _ => (1:ℝ)))
    (x : ξ.predictableL2) (hx : ∀ᵐ z ∂(base d).prod P, z.1 ∉ U → x.val z = 0) :
    x.val ∈ M := by
  let _ := ξ.isProbability
  have he : Mᗮᗮ = M := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact SetLike.coe_injective hc.closure_eq
  rw [← he]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  let D := fun n => spanningSets (base d) n ∩ U ∩ {z | 0 < z.1}
  have hm n : MeasurableSet (D n) :=
    ((measurableSet_spanningSets _ n).inter hu).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hf n : base d (D n) ≠ ∞ := ne_top_of_le_ne_top
    (measure_spanningSets_lt_top _ n).ne (measure_mono fun _ h => h.1.1)
  let S := fun n => D n ×ˢ (univ : Set Ω)
  have hz (n) : (∫ z in S n, x.val z * y z ∂(base d).prod P) = 0 := by
    apply window_zero x y (hm n) (hf n)
    rintro _ ⟨s,A,B,hA,hB,hs,rfl⟩
    let T := D n ∩ (fun z => (z,(0:ℝ))) ⁻¹' B
    have hT : MeasurableSet T := (hm n).inter (hB.preimage (measurable_id.prodMk measurable_const))
    have ht : base d T ≠ ∞ := ne_top_of_le_ne_top (hf n) (measure_mono inter_subset_left)
    obtain ⟨w,hw,hw'⟩ := hb s A T hA hT ht (fun _ h => h.1.1.2)
      (fun z h => hs _ h.2 h.1.2)
    have hfin : (base d).prod P (T ×ˢ A) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top ht (measure_ne_top _ _)
    have hw'' : w = indicatorConstLp 2 (hT.prod (ξ.F.le _ _ hA)) hfin (1:ℝ) :=
      Lp.ext (hw'.trans indicatorConstLp_coeFn.symm)
    have hzero := (M.mem_orthogonal _).mp hy w hw
    rw [hw'',L2.inner_indicatorConstLp_one] at hzero
    rw [integral_indicator ((hm n).prod MeasurableSet.univ),Measure.restrict_restrict
      ((hm n).prod MeasurableSet.univ)]
    have eq : S n ∩ lift ⁻¹' (A ×ˢ B) = T ×ˢ A := by
      ext z
      simp only [S,T,lift,mem_inter_iff,mem_prod,mem_preimage,mem_univ]
      tauto
    exact eq.symm ▸ hzero
  have hi := (Lp.memLp x.val).integrable_mul (Lp.memLp y)
  have ht : Tendsto (fun n => ∫ z in S n, x.val z * y z ∂(base d).prod P)
      atTop (𝓝 (∫ z, x.val z * y z ∂(base d).prod P)) := by
    have hS n : MeasurableSet (S n) := (hm n).prod MeasurableSet.univ
    simp_rw [← integral_indicator (hS _)]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (hi.indicator ((hm n).prod MeasurableSet.univ)).aestronglyMeasurable)
      hi.norm (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [hx,Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))] with z hx' hp
    apply tendsto_const_nhds.congr'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ n, spanningSets (base d) n by simp)
    filter_upwards [eventually_ge_atTop i] with n hn
    by_cases h : z.1 ∈ U
    · exact (indicator_of_mem (show z ∈ S n from ⟨⟨⟨spanningSets_mono hn hi,h⟩,hp⟩,trivial⟩)
        (fun z => x.val z * y z)).symm
    · simp [hx' h,indicator]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n => (hz n).symm))

end LevyIntegration.Noise.GaussianConstruction
