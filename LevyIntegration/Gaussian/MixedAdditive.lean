module

public import LevyIntegration.Gaussian.Mixed
import all LevyIntegration.Gaussian.Mixed
import all LevyIntegration.Algebra.Integral

@[expose] public section

/-! # Countable additivity of the mixed random measure

The Lévy and Gaussian components converge on the same disjoint exhaustion.
The identities allow arbitrary versions of every summand and the union.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

theorem Integral.finset_sum {ι : Type*} {F : ι → Field d Ω} {X : ι → Ω → ℝ}
    (s : Finset ι) (h : ∀ i, W.Integral (F i) (X i)) :
    W.Integral (∑ i ∈ s, F i) (∑ i ∈ s, X i) := by
  choose g hg hx using fun i => (h i).2
  refine ⟨ξ.predictable_finset_sum s (fun i => (h i).1),∑ i ∈ s, g i,?_,?_⟩
  · have he : (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val :=
      map_sum ξ.predictableL2.subtype g s
    rw [he]
    exact (eventuallyEq_sum fun i _ => hg i).trans (Lp.coeFn_finsetSum _ _).symm
  · rw [map_sum]
    exact (eventuallyEq_sum fun i _ => hx i).trans (Lp.coeFn_finsetSum _ _).symm

theorem Integral.countably_additive {B : ℕ → Set (ST d × Ω)} {K : ℕ → Ω → ℝ}
    (hd : Pairwise (Function.onFun Disjoint B))
    (hi : W.Integral ((⋃ j, B j).indicator H) I)
    (hk : ∀ j, W.Integral ((B j).indicator H) (K j)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I :=
  dominated_probability hi.1 hi.energy
    (fun n => Integral.finset_sum (Finset.range n) hk) hi
    (fun n z => (partial_indicators B H hd z).1 n)
    (fun z => (partial_indicators B H hd z).2)

theorem mixed_region_additive (W : ξ.GaussianWhite) (σ : ℝ)
    {B : ℕ → Set (ST d × Ω)} {K : ℕ → Ω → ℝ}
    (hp : ξ.Predictable H) (hb : ∀ j, ξ.PredictableRegion (B j))
    (hd : Pairwise (Function.onFun Disjoint B))
    (hi : (W.mixedRule σ).value ((⋃ j, B j).indicator H) I)
    (hk : ∀ j, (W.mixedRule σ).value ((B j).indicator H) (K j)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I := by
  obtain ⟨X,Y,hx,hy,he⟩ := hi
  choose U V hu hv hf using hk
  have hl := integral_countably_additive hp hb hd hx hu
  have hg := Integral.countably_additive hd hy hv
  refine (probability_sum σ hl hg).congr ?_ he.symm
  intro n
  filter_upwards [ae_all_iff.mpr hf] with ω hω
  simp only [Finset.sum_apply,hω,Finset.sum_add_distrib,Finset.mul_sum]

/-- The values on disjoint deterministic sets add in probability. -/
theorem mixed_countably_additive (W : ξ.GaussianWhite) (σ : ℝ)
    {D : ℕ → Set (ST d)} {Y : ℕ → Ω → ℝ}
    (hm : ∀ j, MeasurableSet (D j)) (hd : Pairwise (Function.onFun Disjoint D))
    (hi : (W.mixedRule σ).value (deterministic ((⋃ j, D j).indicator 1)) I)
    (hy : ∀ j, (W.mixedRule σ).value (deterministic ((D j).indicator 1)) (Y j)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, Y j) atTop I := by
  let B := fun j => (Prod.fst : ST d × Ω → ST d) ⁻¹' D j
  have hb : ∀ j, ξ.PredictableRegion (B j) :=
    fun j => ξ.predictableRegion_of_measurable (hm j)
  have hd' : Pairwise (Function.onFun Disjoint B) :=
    fun _ _ h => Disjoint.preimage Prod.fst (hd h)
  have hp : ξ.Predictable (1 : Field d Ω) := ⟨measurable_const,measurable_const⟩
  have hdet (S : Set (ST d)) :
      deterministic (Ω := Ω) (S.indicator 1) = (Prod.fst ⁻¹' S).indicator 1 := by
    funext z
    by_cases hz : z.1 ∈ S <;> simp [deterministic,hz]
  rw [hdet,preimage_iUnion] at hi
  simp only [hdet] at hy
  exact W.mixed_region_additive σ hp hb hd' hi hy

end LevyIntegration.Noise.GaussianWhite
