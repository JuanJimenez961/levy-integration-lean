module

public import LevyIntegration.Kernel.Extension

@[expose] public section

/-! # Countable additivity on disjoint predictable restrictions -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}

omit m in
theorem indicator_div (A : Set (ST d × Ω)) (H G : Field d Ω) :
    A.indicator H / G = A.indicator (H/G) := by
  funext z
  simp only [Pi.div_apply,indicator]
  split <;> simp

theorem IsIntegral.countably_additive {A : ℕ → Set (ST d × Ω)} {K : ℕ → Ω → ℝ}
    (hi : B.IsIntegral ((⋃ j, A j).indicator H) I)
    (hk : ∀ n, B.IsIntegral ((A n).indicator H) (K n))
    (ha : Pairwise (Function.onFun Disjoint A)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I := by
  have hu := B.normalized_integral.mpr hi
  have hv n := B.normalized_integral.mpr (hk n)
  simp only [indicator_div] at hu hv
  exact SimpleRule.Extension.countably_additive B.normalized_regular.continuous ha hu.1
    (fun n => (hv n).1) hu.2 (fun n => (hv n).2)

end KernelModel
end LevyIntegration.Noise
