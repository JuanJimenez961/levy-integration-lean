module

public import LevyIntegration.Marked.Paths
public import LevyIntegration.Characteristics.Large

@[expose] public section

/-! # Finite variation part and the observed large jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

theorem RealPredictable.large_variation (hr : ξ.RealPredictable R)
    (hf : ξ.LocalMarkCondition R) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, BoundedVariationOn (fun t => ξ.largeProcess R t ω) (Icc 0 T) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => (hr.markUpTo n).retained_integrable (hf n))]
    with ω h
  intro T
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have he (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      ξ.largeProcess R t ω = cumulative markTime (ξ.N ω)
        (retain (Noise.markUpTo n R) 0 ω) t := by
    change _ = rawPath _ _ _
    rw [← largeSum_upTo,markUpTo_twice _ (ht.2.trans hn)]
    rfl
  unfold BoundedVariationOn
  rw [eVariationOn.congr he]
  exact ((cumulative_variation measurable_markTime (h n 0) T).trans_lt ENNReal.ofReal_lt_top).ne

theorem RealPredictable.large_hasSum (hr : ξ.RealPredictable R) (hf : ξ.LocalMarkCondition R)
    (hj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (R ω) t))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : ℝ => above 0 (pathJump (fun u => X u ω) t s)) (ξ.largeProcess R t ω) := by
  filter_upwards [hj,ξ.ae_simpleSample,ae_all_iff.mpr (fun n : ℕ =>
    (hr.markUpTo n).retained_integrable (hf n))] with ω hω hs hi
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have hu := hi n 0
  rw [← markUpTo_retain,Noise.markUpTo,
    integrable_indicator_iff (measurable_markTime measurableSet_Ioc)] at hu
  rw [largeProcess,largeSum_upTo]
  exact sum_of_large_slices hs hω hn hu

end LevyIntegration.Noise
