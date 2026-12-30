module

public import LevyIntegration.Rules.Linear
import all LevyIntegration.Algebra.Integral

@[expose] public section

/-! # The integration operator and countable additivity in probability -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

/-- The predictable integrable fields form a real vector space. -/
def integrableFields (D : ξ.SimpleRule) (hd : D.OrderContinuousOnSimple) :
    Submodule ℝ (Field d Ω) where
  carrier := {H | ξ.Predictable H ∧ D.DaniellIntegrable H}
  zero_mem' := ⟨ξ.simpleField_zero.1,D.extension_zero.integrable⟩
  add_mem' := by
    rintro H G ⟨hp,ha⟩ ⟨hg,hb⟩
    obtain ⟨_,hi⟩ := ha.exists_extension hp
    obtain ⟨_,hj⟩ := hb.exists_extension hg
    exact ⟨hp.add hg,(hi.add hj hd hp hg).integrable⟩
  smul_mem' := by
    rintro c H ⟨hp,ha⟩
    exact ⟨hp.smul c,ha.smul hd hp c⟩

variable (hd : D.OrderContinuousOnSimple)

/-- The value modulo almost sure equality of the Daniell extension. -/
def integralValue (H : D.integrableFields hd) : Ω →ₘ[P] ℝ :=
  let h := H.property.2.exists_extension H.property.1
  AEEqFun.mk h.choose h.choose_spec.aemeasurable.aestronglyMeasurable

theorem extension_integralValue (H : D.integrableFields hd) :
    D.Extension H.val (integralValue hd H) :=
  (H.property.2.exists_extension H.property.1).choose_spec.congr (AEEqFun.coeFn_mk _ _).symm

/-- Real linearity into L⁰, derived from subtraction and uniqueness on simple tests. -/
def integralLinear : D.integrableFields hd →ₗ[ℝ] (Ω →ₘ[P] ℝ) where
  toFun := integralValue hd
  map_add' H G := by
    apply AEEqFun.ext
    exact ((extension_integralValue hd (H+G)).unique
      ((extension_integralValue hd H).add (extension_integralValue hd G) hd
        H.property.1 G.property.1) (H+G).property.1).trans (AEEqFun.coeFn_add _ _).symm
  map_smul' c H := by
    apply AEEqFun.ext
    exact ((extension_integralValue hd (c • H)).unique
      ((extension_integralValue hd H).smul hd H.property.1 c)
      (c • H).property.1).trans (AEEqFun.coeFn_smul _ _).symm

theorem extension_integralLinear (H : D.integrableFields hd) :
    D.Extension H.val (integralLinear hd H) := extension_integralValue hd H

include hd in
theorem extension_finset_sum {ι : Type*} {U : ι → Field d Ω} {V : ι → Ω → ℝ}
    (s : Finset ι) (hp : ∀ i, ξ.Predictable (U i)) (hv : ∀ i, D.Extension (U i) (V i)) :
    D.Extension (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.extension_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hv i).add ih hd (hp i) (ξ.predictable_finset_sum s hp)

include hd in
theorem Extension.countably_additive {A : ℕ → Set (ST d × Ω)}
    (ha : Pairwise (Function.onFun Disjoint A))
    (hp : ξ.Predictable ((⋃ j, A j).indicator H)) (hf : ∀ n, ξ.Predictable ((A n).indicator H))
    (hi : D.Extension ((⋃ j, A j).indicator H) I)
    (hk : ∀ n, D.Extension ((A n).indicator H) (K n)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I := by
  have hm n := ξ.predictable_finset_sum (Finset.range n) hf
  refine hi.tendsto_of_mean hd hp hm (fun n => extension_finset_sum hd _ hf hk) ?_
  refine hi.integrable.dominated hd hp (fun n => (hm n).sub hp) (fun n z => ?_) (fun z => ?_)
  · rw [Pi.sub_apply,abs_sub_comm]
    exact (partial_indicators A H ha z).1 n
  · simpa only [Pi.sub_apply,sub_self] using (partial_indicators A H ha z).2.sub
      (tendsto_const_nhds (x := (⋃ j, A j).indicator H z))

end SimpleRule
end LevyIntegration.Noise
