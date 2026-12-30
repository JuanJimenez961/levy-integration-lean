module

public import LevyIntegration.DaniellCalculus.Increasing

@[expose] public section

/-! # The atomless part of a quadratic variation measure -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {x a : ℝ → ℝ} {s t : ℝ} {k : ℕ → ℕ}

def atomPoints (μ : Measure ℝ) : Set ℝ := {r | 0 < μ {r}}

theorem atomPoints_countable (μ : Measure ℝ) [SFinite μ] : (atomPoints μ).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (As := fun r : ℝ => {r})
    (fun r => measurableSet_singleton r) (fun _ _ h => disjoint_singleton.mpr h)

def diffuse (μ : Measure ℝ) : Measure ℝ := μ.restrict (atomPoints μ)ᶜ

instance (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (diffuse μ) := by
  unfold diffuse
  infer_instance

instance (μ : Measure ℝ) : NullSingletonClass (diffuse μ) := by
  constructor
  intro r
  rw [diffuse,Measure.restrict_apply (measurableSet_singleton r)]
  by_cases h : 0 < μ {r}
  · have hr : r ∈ atomPoints μ := h
    simp [hr]
  exact measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp (not_lt.mp h))

theorem hasSum_atoms {μ : Measure ℝ} [SFinite μ] {U : Set ℝ} (hu : μ U ≠ ∞) :
    HasSum (U.indicator fun r => μ.real {r}) (μ.real U - (diffuse μ).real U) := by
  have hc := atomPoints_countable μ
  rw [diffuse,measureReal_restrict_apply' hc.measurableSet.compl,← sdiff_eq,
    ← measureReal_inter_add_sdiff hc.measurableSet hu,add_sub_cancel_right]
  have hs : support (U.indicator fun r => μ.real {r}) ⊆ U ∩ atomPoints μ := by
    intro r hr
    have he := mem_support.mp hr
    refine ⟨by_contra fun h => he (indicator_of_notMem h _),?_⟩
    by_contra h
    have h0 : μ {r} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    exact he (by simp [indicator,measureReal_def,h0])
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  have he : μ (U ∩ atomPoints μ) = ∑' r : ↥(U ∩ atomPoints μ), μ {r.val} := by
    simpa only [biUnion_of_singleton] using measure_biUnion (μ := μ) (s := U ∩ atomPoints μ) (f := fun r => {r}) (hc.mono inter_subset_right)
      (fun _ _ _ _ h => disjoint_singleton.mpr h) (fun r _ => measurableSet_singleton r)
  have ht : μ (U ∩ atomPoints μ) ≠ ∞ := ne_top_of_le_ne_top hu (measure_mono inter_subset_left)
  have hf (r : ↥(U ∩ atomPoints μ)) : μ {r.val} ≠ ∞ :=
    ne_top_of_le_ne_top ht (measure_mono (singleton_subset_iff.mpr r.property))
  rw [measureReal_def,he,ENNReal.tsum_toReal_eq hf]
  rw [he] at ht
  exact (ENNReal.hasSum_toReal ht).congr_fun fun r => by
    simp only [comp_apply,indicator_of_mem r.property.1,measureReal_def]

namespace SquareClock

def continuousMeasure (h : SquareClock x a) := diffuse h.stieltjes.measure

instance (h : SquareClock x a) : IsLocallyFiniteMeasure h.continuousMeasure :=
  inferInstanceAs (IsLocallyFiniteMeasure (diffuse h.stieltjes.measure))

instance (h : SquareClock x a) : NullSingletonClass h.continuousMeasure :=
  inferInstanceAs (NullSingletonClass (diffuse h.stieltjes.measure))

theorem split (h : SquareClock x a) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    HasSum (fun r : Ioc 0 T => (Ioc s t).indicator (fun u => (x u - leftLim x u)^2) r)
      (a t - a s - h.continuousMeasure.real (Ioc s t)) := by
  have he : h.stieltjes.measure.real (Ioc s t) = a t - a s := by
    rw [measureReal_def,StieltjesFunction.measure_Ioc]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (h.monotone hst))
  have hm := hasSum_atoms (μ := h.stieltjes.measure) (U := Ioc s t) measure_Ioc_lt_top.ne
  rw [he] at hm
  have hsub : support ((Ioc s t).indicator (fun r => h.stieltjes.measure.real {r})) ⊆ Ioc s t :=
    support_indicator_subset
  refine ((hasSum_subtype_iff_of_support_subset
    (hsub.trans (Ioc_subset_Ioc hs ht))).mpr hm).congr_fun ?_
  intro r
  simp only [comp_apply,indicator]
  split
  · rw [measureReal_def,StieltjesFunction.measure_singleton]
    change _ = (ENNReal.ofReal (a r - leftLim a r)).toReal
    rw [h.jump _ r.property.1,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

end SquareClock

end LevyIntegration.Ito
