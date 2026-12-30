module

public import LevyIntegration.SpatialDaniell.Weight
public import LevyIntegration.Kernel.Sets

@[expose] public section

/-! # Algebra, locality and dominated convergence of spatial Lévy integrals -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

omit m in
theorem pull_add (T : Transport d μ) (H G : Integrand E Ω) :
    T.pull (H+G) = T.pull H + T.pull G := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [Pi.add_apply,T.pull_inside _ hy,T.pull_inside _ hy,T.pull_inside _ hy]
    rfl
  simp [T.pull_outside _ hy]

omit m in
theorem pull_smul (T : Transport d μ) (H : Integrand E Ω) (c : ℝ) :
    T.pull (c • H) = c • T.pull H := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [Pi.smul_apply,T.pull_inside _ hy,T.pull_inside _ hy]
    rfl
  simp [T.pull_outside _ hy]

omit m in
theorem pull_indicator (T : Transport d μ) (H : Integrand E Ω) (A : Set ((ℝ × E) × Ω)) :
    T.pull (A.indicator H) =
      ((fun q : ST d × Ω => (T.point q.1,q.2)) ⁻¹' A).indicator (T.pull H) := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [T.pull_inside _ hy]
    let f : ST d × Ω → (ℝ × E) × Ω := fun q => (T.point q.1,q.2)
    by_cases h : (T.point y,ω) ∈ A
    · rw [indicator_of_mem h,indicator_of_mem (show (y,ω) ∈ f ⁻¹' A from h),T.pull_inside _ hy]
    rw [indicator_of_notMem h,indicator_of_notMem (show (y,ω) ∉ f ⁻¹' A from h)]
  simp [indicator,T.pull_outside _ hy]

theorem dominated (T : Transport d μ) (hi : B.IsIntegral (T.pull H) I)
    (hg : Measurable[predictableSpace ξ E] G)
    (h : ∀ᵐ ω ∂P, ∃ c : ℝ, ∀ y, |G (y,ω)| ≤ c * |H (y,ω)|) :
    ∃ J, B.IsIntegral (T.pull G) J := by
  apply B.laws.dominated hi (T.pull_predictable hg)
  filter_upwards [h] with ω hω
  obtain ⟨c,hc⟩ := hω
  refine ⟨c,fun y => ?_⟩
  by_cases hy : y ∈ T.domain
  · rw [T.pull_inside _ hy,T.pull_inside _ hy]
    exact hc _
  simp [T.pull_outside _ hy]

theorem tendsto_of_dominated {F : ℕ → Integrand E Ω} {K : ℕ → Ω → ℝ}
    (hi : B.IsIntegral (T.pull H) I) (hj : B.IsIntegral (T.pull G) J)
    (hk : ∀ n, B.IsIntegral (T.pull (F n)) (K n))
    (hb : ∀ n q, |H q - F n q| ≤ |G q|) (ht : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (H q))) :
    TendstoInMeasure P K atTop I := by
  apply B.laws.limit hi hj hk _ (T.pull_limit ht)
  intro n
  simpa only [pull_sub,Pi.sub_apply] using T.pull_mono (G := H-F n) (H := G) (hb n)

theorem countably_additive {A : ℕ → Set ((ℝ × E) × Ω)} {K : ℕ → Ω → ℝ}
    (hi : B.IsIntegral (T.pull ((⋃ j, A j).indicator H)) I)
    (hk : ∀ n, B.IsIntegral (T.pull ((A n).indicator H)) (K n))
    (ha : Pairwise (Function.onFun Disjoint A)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I := by
  simp only [pull_indicator,preimage_iUnion] at hi hk
  exact KernelModel.IsIntegral.countably_additive hi hk fun _ _ hij => (ha hij).preimage _

end Transport
end Spatial
end LevyIntegration
