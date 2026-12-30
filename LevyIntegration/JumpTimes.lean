module

public import LevyIntegration.Collision
import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-! # Simplicity in time of the Poisson measure

The collision estimate is applied to a partition of time alone, so it
also rules out simultaneous points with different spatial coordinates.
All assertions about times and integrands hold on one common event.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ}

/-- Jump of a path in (0,t], extended by zero for the product over ℝ. -/
def pathJump (M : ℝ≥0 → ℝ) (t : ℝ≥0) (s : ℝ) :=
  if s ∈ Ioc 0 (t:ℝ) then M s.toNNReal - Function.leftLim M s.toNNReal else 0

def markTime (a : Mark d) : ℝ := a.1.1

theorem measurable_markTime : Measurable (markTime (d := d)) := measurable_fst.fst

/-- A sample is carried by a countable set of unit atoms at distinct positive times. -/
structure SimpleSample (μ : Measure (Mark d)) : Prop where
  sigmaFinite : SigmaFinite μ
  countable : {a | μ {a} ≠ 0}.Countable
  carried : ∀ᵐ a ∂μ, μ {a} ≠ 0
  positive : ∀ a, μ {a} ≠ 0 → 0 < markTime a
  slice : ∀ a, μ {a} ≠ 0 → μ.restrict (markTime ⁻¹' {markTime a}) = Measure.dirac a

namespace Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (ξ : Noise d P)

theorem intensity_time_null (t : ℝ) : ξ.intensity (markTime ⁻¹' {t}) = 0 := by
  let _ := ξ.sigmaFinite
  have he : markTime (d := d) ⁻¹' {t} =
      ({t} ×ˢ (univ : Set (Space d))) ×ˢ (univ : Set ℝ) := by
    ext a
    simp [markTime]
  rw [he, intensity, Measure.prod_prod, base, Measure.prod_prod, measure_singleton,
    zero_mul, zero_mul]

private theorem window_simple {W : Set (Mark d)} (hw : MeasurableSet W)
    (hf : ξ.intensity W ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ξ.N ω (markTime ⁻¹' {t} ∩ W) ≤ 1 := by
  let μ := (ξ.intensity.restrict W).map markTime
  let _ : IsFiniteMeasure (ξ.intensity.restrict W) := isFiniteMeasure_restrict.mpr hf
  have hμ (t : ℝ) : μ {t} = 0 := by
    unfold μ
    rw [Measure.map_apply measurable_markTime (measurableSet_singleton t)]
    exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (ξ.intensity_time_null t))
  rw [ae_iff, ← nonpos_iff_eq_zero]
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  rw [zero_add]
  let ε := (δ : ℝ≥0∞) / ξ.intensity W
  have he : 0 < ε := ENNReal.div_pos (by exact_mod_cast hδ.ne') hf
  choose U hu ho hs using fun t : ℝ =>
    Set.exists_isOpen_lt_of_lt {t} ε (show μ {t} < ε by rw [hμ]; exact he)
  obtain ⟨k,hk⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun t _ => mem_iUnion.mpr ⟨t, hu t (mem_singleton _)⟩)
  let V := disjointed (U ∘ k)
  have hm : ∀ i, MeasurableSet (V i) :=
    MeasurableSet.disjointed (fun i => (ho (k i)).measurableSet)
  let B := fun i => markTime (d := d) ⁻¹' V i ∩ W
  have hb i : MeasurableSet (B i) := (measurable_markTime (hm i)).inter hw
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (disjoint_disjointed (U ∘ k) hij) hi.1 hj.1
  have hsub i : B i ⊆ W := inter_subset_right
  have hle i : ξ.intensity (B i) ≤ ε := by
    have hm' : μ (V i) = ξ.intensity (B i) := by
      unfold μ B
      rw [Measure.map_apply measurable_markTime (hm i), Measure.restrict_apply' hw]
    rw [← hm']
    exact (measure_mono (disjointed_subset (U ∘ k) i)).trans (hs (k i)).le
  calc
    _ ≤ P (⋃ i, {ω | 1 < ξ.N ω (B i)}) := by
      apply measure_mono
      intro ω hω
      obtain ⟨t,ht⟩ := not_forall.mp hω
      have ht' : t ∈ ⋃ i, V i := by
        unfold V
        rw [iUnion_disjointed]
        exact hk (mem_univ t)
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht'
      exact mem_iUnion.mpr ⟨i,(lt_of_not_ge ht).trans_le (measure_mono
        (inter_subset_inter (preimage_mono (singleton_subset_iff.mpr hi)) (Subset.refl W)))⟩
    _ ≤ ∑' i, P {ω | 1 < ξ.N ω (B i)} := measure_iUnion_le _
    _ ≤ ∑' i, ε * ξ.intensity (B i) := by
      apply tsum_le_tsum
      intro i
      refine (ξ.collision_probability (hb i)
        (ne_top_of_le_ne_top hf (measure_mono (hsub i)))).trans ?_
      rw [sq]
      exact mul_le_mul' (hle i) le_rfl
    _ ≤ δ := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hd hb]
      exact (mul_le_mul' le_rfl (measure_mono (iUnion_subset hsub))).trans
        (ENNReal.mul_le_of_le_div le_rfl)

private theorem ae_finite_windows :
    ∀ᵐ ω ∂P, ∀ n, ξ.N ω (spanningSets ξ.intensity n) ≠ ∞ := by
  filter_upwards [ξ.positiveTimes, ae_all_iff.mpr fun n => ξ.ae_nat_count
    ((measurableSet_spanningSets ξ.intensity n).diff
      (measurableSet_le measurable_markTime (measurable_const (a := (0:ℝ)))))
    (fun _ ha => lt_of_not_ge ha.2)
    (ne_top_of_le_ne_top (measure_spanningSets_lt_top ξ.intensity n).ne
      (measure_mono sdiff_subset))] with ω hp hω
  intro n
  obtain ⟨k,hk⟩ := hω n
  unfold markTime at hk
  rw [measure_sdiff_null hp] at hk
  exact hk.trans_ne (ENNReal.natCast_ne_top _)

/-- The jump at a random time comes from at most one point, simultaneously
for all times. No separate simplicity hypothesis is imposed on the noise. -/
theorem ae_simpleSample : ∀ᵐ ω ∂P, SimpleSample (ξ.N ω) := by
  let W := spanningSets ξ.intensity
  filter_upwards [ξ.ae_finite_windows, ξ.ae_null_of_lt_one, ξ.positiveTimes,
    ae_all_iff.mpr fun n => ξ.window_simple (measurableSet_spanningSets ξ.intensity n)
      (measure_spanningSets_lt_top ξ.intensity n).ne] with ω hf hg hp ht
  let μ := ξ.N ω
  have cover (a : Mark d) : ∃ n, a ∈ W n := by
    rw [← mem_iUnion, iUnion_spanningSets]
    exact mem_univ _
  have high (a : Mark d) (ha : μ {a} ≠ 0) : 1 ≤ μ {a} :=
    le_of_not_gt fun h => ha (hg _ h)
  have low (t : ℝ) : μ (markTime ⁻¹' {t}) ≤ 1 := by
    have hm : Monotone (fun n => markTime (d := d) ⁻¹' {t} ∩ W n) :=
      fun _ _ h _ hx => ⟨hx.1,spanningSets_mono h hx.2⟩
    have hu : (⋃ n, markTime (d := d) ⁻¹' {t} ∩ W n) = markTime ⁻¹' {t} := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [← hu, hm.measure_iUnion]
    exact iSup_le fun n => ht n t
  have carried : ∀ᵐ a ∂μ, μ {a} ≠ 0 := by
    have hw (n : ℕ) : ∀ᵐ a ∂μ, a ∈ W n → μ {a} ≠ 0 := by
      rw [← ae_restrict_iff' (measurableSet_spanningSets ξ.intensity n)]
      let _ : IsFiniteMeasure (μ.restrict (W n)) := isFiniteMeasure_restrict.mpr (hf n)
      filter_upwards [Measure.support_mem_ae] with a ha
      intro hz
      obtain ⟨U,hU,ho,hl⟩ := Set.exists_isOpen_lt_of_lt {a} 1
        ((Measure.restrict_apply_le (μ := μ) (W n) {a}).trans_lt (hz.trans_lt zero_lt_one))
      have hpos := (Measure.mem_support_iff_forall a).mp ha U (ho.mem_nhds (hU (mem_singleton _)))
      rw [Measure.restrict_apply ho.measurableSet] at hpos hl
      exact hpos.ne' (hg _ hl)
    filter_upwards [ae_all_iff.mpr hw] with a ha
    obtain ⟨n,hn⟩ := cover a
    exact ha n hn
  let hσ : SigmaFinite μ := ⟨⟨W, fun _ => mem_univ _,
    fun n => lt_top_iff_ne_top.mpr (hf n), iUnion_spanningSets _⟩⟩
  refine ⟨hσ, ?_, carried, ?_, ?_⟩
  · simpa only [pos_iff_ne_zero] using
      (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
        (As := fun a => {a}) measurableSet_singleton
        (fun _ _ h => disjoint_singleton.mpr h))
  · intro a ha
    exact lt_of_not_ge fun h => ha (measure_mono_null (singleton_subset_iff.mpr h) hp)
  · intro a ha
    let S := markTime (d := d) ⁻¹' {markTime a}
    have hs : {a} ⊆ S := singleton_subset_iff.mpr rfl
    have he := le_antisymm ((measure_mono hs).trans (low _)) (high a ha)
    have hae : S =ᵐ[μ] ({a} : Set (Mark d)) :=
      ae_eq_of_subset_of_measure_ge hs ((low _).trans_eq he.symm)
        (measurableSet_singleton _).nullMeasurableSet (ne_top_of_le_ne_top ENNReal.one_ne_top (low _)) |>.symm
    rw [Measure.restrict_congr_set hae, Measure.restrict_singleton, he, one_smul]

end Noise

/-- Total amplitude on a time slice. On a simple sample this is zero or a single value. -/
def sliceValue (μ : Measure (Mark d)) (q : Mark d → ℝ) (s : ℝ) :=
  ∫ a in markTime ⁻¹' {s}, q a ∂μ

namespace SimpleSample

variable {μ : Measure (Mark d)} (h : SimpleSample μ)
include h

theorem sliceValue_at (q : Mark d → ℝ) (a : Mark d) (ha : μ {a} ≠ 0) :
    sliceValue μ q (markTime a) = q a := by
  rw [sliceValue, h.slice a ha, integral_dirac]

theorem slice_null {s : ℝ} (hs : s ∉ markTime '' {a | μ {a} ≠ 0}) :
    μ (markTime ⁻¹' {s}) = 0 := by
  apply le_zero_iff.mp
  refine (measure_mono_ae ?_).trans (measure_empty (μ := μ)).le
  filter_upwards [h.carried] with a ha using fun he => (hs ⟨a,ha,he⟩).elim

/-- Sum an arbitrary integrable jump transform over actual times, even when
the untransformed kernel has no first moment. -/
theorem hasSum_slices (q : Mark d → ℝ) (f : ℝ → ℝ → ℝ) (hz : ∀ t, f t 0 = 0)
    (hi : Integrable (fun a => f (markTime a) (q a)) μ) :
    HasSum (fun t => f t (sliceValue μ q t)) (∫ a, f (markTime a) (q a) ∂μ) := by
  let S := markTime '' {a | μ {a} ≠ 0}
  let _ : Countable S := (h.countable.image markTime).to_subtype
  let B := fun t : S => markTime (d := d) ⁻¹' {(t:ℝ)}
  have hm : ∀ t, MeasurableSet (B t) := fun _ => measurable_markTime (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (Subtype.ext ((show _ = (i:ℝ) from hi).symm.trans hj))
  have hu : ∀ᵐ a ∂μ, a ∈ ⋃ t, B t := by
    filter_upwards [h.carried] with a ha
    exact mem_iUnion.mpr ⟨⟨markTime a, a, ha, rfl⟩,rfl⟩
  have hsum := hasSum_integral_iUnion hm hd hi.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem hu] at hsum
  apply (hasSum_subtype_iff_of_support_subset (s := S) ?_).mp
  · apply hsum.congr_fun
    rintro ⟨t,a,ha,rfl⟩
    change f _ (sliceValue μ q (markTime a)) =
      ∫ b in markTime ⁻¹' {markTime a}, f (markTime b) (q b) ∂μ
    rw [h.sliceValue_at q a ha, h.slice a ha, integral_dirac]
  · intro t ht
    by_contra he
    apply ht
    simp [sliceValue, Measure.restrict_eq_zero.mpr (h.slice_null he), hz]

end SimpleSample

theorem SimpleSample.slice_transform {μ : Measure (Mark d)} (h : SimpleSample μ) (q : Mark d → ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) (s : ℝ) :
    sliceValue μ (fun a => f (q a)) s = f (sliceValue μ q s) := by
  by_cases ht : s ∈ markTime '' {a | μ {a} ≠ 0}
  · obtain ⟨a,ha,rfl⟩ := ht
    rw [h.sliceValue_at _ a ha, h.sliceValue_at q a ha]
  · simp [sliceValue, Measure.restrict_eq_zero.mpr (h.slice_null ht), hf]

theorem pathJump_eq {μ : Measure (Mark d)} (q : Mark d → ℝ) {M : ℝ≥0 → ℝ}
    (hj : ∀ t : ℝ≥0, Tendsto M (𝓝[<] t) (𝓝 (M t - sliceValue μ q t)))
    (t : ℝ≥0) (s : ℝ) :
    pathJump M t s = sliceValue μ ((markTime ⁻¹' Ioc 0 (t:ℝ)).indicator q) s := by
  let S := markTime (d := d) ⁻¹' Ioc 0 (t:ℝ)
  unfold pathJump
  by_cases hs : s ∈ Ioc 0 (t:ℝ)
  · let _ : (𝓝[<] s.toNNReal).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, Real.toNNReal_pos.mpr hs.1⟩
    rw [ite_eq_left hs, leftLim_eq_of_tendsto (hj _), sub_sub_cancel,
      Real.coe_toNNReal _ hs.1.le]
    apply setIntegral_congr_ae (measurable_markTime (measurableSet_singleton _))
    exact ae_of_all _ fun a ha => (indicator_of_mem
      (show a ∈ S from mem_preimage.mpr ((show markTime a = s from ha).symm ▸ hs)) _).symm
  · rw [ite_eq_right hs, sliceValue]
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun a ha => indicator_of_notMem
      (show a ∉ S from fun hm => hs ((show markTime a = s from ha) ▸
        (show markTime a ∈ Ioc 0 (t:ℝ) from hm))) _

end LevyIntegration
