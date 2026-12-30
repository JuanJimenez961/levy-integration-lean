module

public import LevyIntegration.Mixed.Convergence
import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

/-! # The coupling extends from sets to deterministic integrals

The jump and white-noise tests may be different and may overlap.
Neither the test functions nor their supports need to be bounded.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

open ProbabilityTheory WithLp
variable {f g : ST d → ℝ} {X Y : Ω → ℝ}

private theorem simple_tests (ξ : Noise d P) (hf : Measurable f) :
    ∃ F : ℕ → ST d → ℝ, (∀ j, Measurable (F j)) ∧
      (∀ j, ξ.SimpleField (deterministic (F j))) ∧
      (∀ j y, |f y - F j y| ≤ |f y|) ∧
      (∀ y, Tendsto (fun j => F j y) atTop (𝓝 (f y))) := by
  let _ := ξ.isProbability
  obtain ⟨ω⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  obtain ⟨S,hS,_,he,ht⟩ := ξ.simple_dominated (ξ.deterministic_predictable hf)
  let F := fun n y => S n (y,ω)
  have hm (n) : Measurable (F n) :=
    (hS n).1.measurable.comp (measurable_id.prodMk measurable_const)
  refine ⟨F,hm,?_,fun j y => he j (y,ω),fun y => ht (y,ω)⟩
  intro j
  obtain ⟨_,hr,D,hD,hμ,hz⟩ := hS j
  exact ⟨ξ.deterministic_predictable (hm j),hr.subset (by
    rintro _ ⟨z,rfl⟩
    exact ⟨(z.1,ω),rfl⟩),D,hD,hμ,fun z h => hz (z.1,ω) h⟩

private theorem expand_test (hf : Measurable f) (hs : ξ.SimpleField (deterministic f)) :
    ∃ (s : Finset ℝ) (D : s → Set (ST d)), (∀ i, MeasurableSet (D i)) ∧
      (∀ i, base d (D i) ≠ ∞) ∧
      deterministic (Ω := Ω) f = ∑ i, i.val • deterministic ((D i).indicator 1) := by
  classical
  let _ := ξ.isProbability
  obtain ⟨_,hr,A,hA,hμ,hz⟩ := hs
  let s := hr.toFinset
  let D := fun i : s => A ∩ f ⁻¹' {i.val}
  refine ⟨s,D,fun i => hA.inter (hf (measurableSet_singleton _)),
    fun i => ne_top_of_le_ne_top hμ (measure_mono inter_subset_left),?_⟩
  funext z
  rw [Finset.sum_apply]
  by_cases h : z.1 ∈ A
  · let i : s := ⟨f z.1,hr.mem_toFinset.mpr ⟨z,rfl⟩⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [deterministic,D,i,h]
    · intro j _ hji
      have hne : f z.1 ≠ j.val := fun e => hji (Subtype.ext e.symm)
      simp [deterministic,D,hne]
  · rw [hz z h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp [deterministic,D,h]

private theorem independent_simple (B : ξ.MixedBasis) (hf : Measurable f) (hg : Measurable g)
    (hs : ξ.SimpleField (deterministic f)) (ht : ξ.SimpleField (deterministic g)) :
    ∃ X Y, ξ.IsIntegral (deterministic f) X ∧ B.white.LocalIntegral (deterministic g) Y ∧
      IndepFun X Y P := by
  obtain ⟨s,D,hd,hD,ef⟩ := expand_test hf hs
  obtain ⟨r,A,ha,hA,eg⟩ := expand_test hg ht
  let U : s ⊕ r → Set (ST d) := Sum.elim D A
  have hm : ∀ i, MeasurableSet (U i) := by
    rintro (i|i)
    · exact hd i
    · exact ha i
  have hu : ∀ i, base d (U i) ≠ ∞ := by
    rintro (i|i)
    · exact hD i
    · exact hA i
  have hex (i) : ∃ J G, ξ.IsIntegral (deterministic ((U i).indicator 1)) J ∧
      B.white.Integral (deterministic ((U i).indicator 1)) G := by
    obtain ⟨_,_,_,J,G,hj,hg,_⟩ := B.exists_value (hm i) (hu i)
    exact ⟨J,G,hj,hg⟩
  choose J G hj hG using hex
  let a := fun x : (s ⊕ r) → ℝ => ∑ i : s, i.val * x (.inl i)
  let b := fun x : (s ⊕ r) → ℝ => ∑ i : r, i.val * x (.inr i)
  have ha' : Measurable a := by unfold a; fun_prop
  have hb' : Measurable b := by unfold b; fun_prop
  refine ⟨∑ i : s, i.val • J (.inl i),∑ i : r, i.val • G (.inr i),?_,?_,?_⟩
  · rw [ef]
    have hp (i) : ξ.Predictable (deterministic ((D i).indicator 1)) :=
      ξ.deterministic_predictable (measurable_const.indicator (hd i))
    exact ξ.integral_finset_sum Finset.univ (fun i => (hp i).smul i.val)
      (fun i => (hj (.inl i)).smul (hp i) i.val)
  · rw [eg]
    exact LocalIntegral.finset_sum Finset.univ (fun i => (hG (.inr i)).localIntegral.smul i.val)
  · apply ((B.independent _ U J G hm hu hj hG).comp ha' hb').congr
    · filter_upwards with ω
      simp [a,Finset.sum_apply]
    · filter_upwards with ω
      simp [b,Finset.sum_apply]

private theorem independent_limit [IsProbabilityMeasure P] {U V : ℕ → Ω → ℝ}
    (hu : ∀ n, AEMeasurable (U n) P) (hv : ∀ n, AEMeasurable (V n) P)
    (hx : AEMeasurable X P) (hy : AEMeasurable Y P)
    (ha : TendstoInMeasure P U atTop X) (hb : TendstoInMeasure P V atTop Y)
    (hi : ∀ n, IndepFun (U n) (V n) P) : IndepFun X Y P := by
  obtain ⟨φ,hφ,hx'⟩ := ha.exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hy'⟩ := (hb.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  let Z := fun n ω => toLp 2 (U n ω,V n ω)
  let L := fun ω => toLp 2 (X ω,Y ω)
  have hz (n) : AEMeasurable (Z n) P := by unfold Z; fun_prop
  have hl : AEMeasurable L P := by unfold L; fun_prop
  have hseq : ∀ᵐ ω ∂P, Tendsto (fun n => Z (φ (ψ n)) ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hx',hy'] with ω h1 h2
    have hc : Continuous (toLp 2 : ℝ × ℝ → _) := by fun_prop
    exact (hc.tendsto _).comp ((h1.comp hψ.tendsto_atTop).prodMk_nhds h2)
  apply (indepFun_iff_charFun_prod hx hy).mpr
  intro t
  have hc := (tendstoInDistribution_of_ae_tendsto (fun n => hz (φ (ψ n))) hl hseq).tendsto_charFun t
  have hd := ((ha.tendstoInDistribution hu).tendsto_charFun t.ofLp.1).mul
    ((hb.tendstoInDistribution hv).tendsto_charFun t.ofLp.2)
  apply tendsto_nhds_unique hc
  exact (hd.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).congr' <|
    Eventually.of_forall fun n =>
      ((indepFun_iff_charFun_prod (hu _) (hv _)).mp (hi (φ (ψ n))) t).symm

theorem independent_deterministic (B : ξ.MixedBasis) (hf : Measurable f) (hg : Measurable g)
    (hx : ξ.IsIntegral (deterministic f) X) (hy : B.white.LocalIntegral (deterministic g) Y) :
    IndepFun X Y P := by
  let _ := ξ.isProbability
  obtain ⟨F,hF,hs,he,ht⟩ := simple_tests ξ hf
  obtain ⟨G,hG,hr,ha,hb⟩ := simple_tests ξ hg
  choose U V hu hv hi using fun n => B.independent_simple (hF n) (hG n) (hs n) (hr n)
  have hp := ξ.deterministic_predictable hf
  exact independent_limit (fun n => (hu n).aemeasurable (hs n).1)
    (fun n => (hv n).aemeasurable) (hx.aemeasurable hp) hy.aemeasurable
    (hx.tendsto_of_dominated hp hp hx.1 (fun n => (hs n).1) hu
      (fun n z => he n z.1) (fun z => ht z.1))
    (hy.tendsto_of_dominated hv hy.predictable hy.finite
      (fun n z => ha n z.1) (fun z => hb z.1)) hi

end LevyIntegration.Noise.MixedBasis
