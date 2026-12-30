module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.LeftRightLim

@[expose] public section

/-! Adapted from StablePAM/ComparisonItoPrimitive.lean.

 Right and left primitives of an integrable marked measure. -/
open MeasureTheory Set Filter Function
open scoped Topology
namespace LevyIntegration.Ito

variable {A : Type*} [MeasurableSpace A] {τ : A → ℝ} {ν : Measure A} {j : A → ℝ}

noncomputable def timePrimitive (τ : A → ℝ) (ν : Measure A) (j : A → ℝ) (s : ℝ) :=
  ∫ z in τ ⁻¹' Iic s, j z ∂ν

noncomputable def timePrelimit (τ : A → ℝ) (ν : Measure A) (j : A → ℝ) (s : ℝ) :=
  ∫ z in τ ⁻¹' Iio s, j z ∂ν

theorem timePrimitive_sub_prelimit (hτ : Measurable τ) (hj : Integrable j ν) (s : ℝ) :
    timePrimitive τ ν j s - timePrelimit τ ν j s = ∫ z in τ ⁻¹' {s}, j z ∂ν := by
  have e : τ ⁻¹' Iic s = (τ ⁻¹' Iio s) ∪ (τ ⁻¹' {s}) := by ext; simp [le_iff_lt_or_eq]
  have hd : Disjoint (τ ⁻¹' Iio s) (τ ⁻¹' {s}) := disjoint_left.mpr fun _ h₁ h₂ => h₁.ne h₂
  rw [timePrimitive,timePrelimit,e,setIntegral_union hd (hτ (measurableSet_singleton s)) hj.integrableOn hj.integrableOn]
  ring

theorem timePrimitive_sub (hτ : Measurable τ) (hj : Integrable j ν) {a b : ℝ} (hab : a ≤ b) :
    timePrimitive τ ν j b - timePrimitive τ ν j a = ∫ z in τ ⁻¹' Ioc a b, j z ∂ν := by
  have e : τ ⁻¹' Iic b = (τ ⁻¹' Iic a) ∪ (τ ⁻¹' Ioc a b) := by ext; simp; grind
  have hd : Disjoint (τ ⁻¹' Iic a) (τ ⁻¹' Ioc a b) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁) h₂.1
  rw [timePrimitive,timePrimitive,e,setIntegral_union hd (hτ measurableSet_Ioc) hj.integrableOn hj.integrableOn]
  ring

theorem timePrimitive_left (hτ : Measurable τ) (hj : Integrable j ν) (s : ℝ) :
    Tendsto (timePrimitive τ ν j) (𝓝[<] s) (𝓝 (timePrelimit τ ν j s)) := by
  let F := fun r : ℝ => (τ ⁻¹' Iic r).indicator j
  let G := (τ ⁻¹' Iio s).indicator j
  have hp : ∀ z, Tendsto (fun r => F r z) (𝓝[<] s) (𝓝 (G z)) := by
    intro z
    apply tendsto_const_nhds.congr'
    by_cases hz : τ z < s
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz)] with r hr
      simp only [F,G,indicator_of_mem (show z ∈ τ ⁻¹' Iic r from (show τ z < r from hr).le),
        indicator_of_mem (show z ∈ τ ⁻¹' Iio s from hz)]
    · filter_upwards [self_mem_nhdsWithin (s := Iio s)] with r hr
      have hn : ¬τ z ≤ r := not_le.mpr (lt_of_lt_of_le hr (le_of_not_gt hz))
      simp [F,G,hz,hn]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (F := F) (f := G) (fun z => ‖j z‖)
    (Eventually.of_forall fun r => hj.aestronglyMeasurable.indicator (hτ measurableSet_Iic))
    (Eventually.of_forall fun r => ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
    hj.norm (ae_of_all _ hp)
  change Tendsto (fun r => ∫ z in τ ⁻¹' Iic r, j z ∂ν) _ _
  simpa only [timePrimitive,timePrelimit,F,G,integral_indicator (hτ measurableSet_Iic),
    integral_indicator (hτ measurableSet_Iio)] using h

theorem timePrimitive_right (hτ : Measurable τ) (hj : Integrable j ν) (s : ℝ) :
    ContinuousWithinAt (timePrimitive τ ν j) (Ici s) s := by
  let F := fun r : ℝ => (τ ⁻¹' Iic r).indicator j
  have hp : ∀ z, Tendsto (fun r => F r z) (𝓝[≥] s) (𝓝 (F s z)) := by
    intro z
    apply tendsto_const_nhds.congr'
    by_cases hz : τ z ≤ s
    · filter_upwards [self_mem_nhdsWithin (s := Ici s)] with r hr
      simp only [F,indicator_of_mem (show z ∈ τ ⁻¹' Iic r from hz.trans hr),
        indicator_of_mem (show z ∈ τ ⁻¹' Iic s from hz)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hz))] with r hr
      have hn : ¬τ z ≤ r := not_le.mpr hr
      simp [F,hz,hn]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (F := F) (f := F s) (fun z => ‖j z‖)
    (Eventually.of_forall fun r => hj.aestronglyMeasurable.indicator (hτ measurableSet_Iic))
    (Eventually.of_forall fun r => ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
    hj.norm (ae_of_all _ hp)
  change Tendsto (fun r => ∫ z in τ ⁻¹' Iic r, j z ∂ν) _ _
  simpa only [ContinuousWithinAt,timePrimitive,F,integral_indicator (hτ measurableSet_Iic)] using h

end LevyIntegration.Ito
