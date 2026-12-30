module

public import LevyIntegration.Ito.Test

@[expose] public section

/-! Adapted from StablePAM/ComparisonItoChain.lean.

 A finite-variation change of variables proved by telescoping and dominated convergence. -/
open MeasureTheory Set Filter Function
open scoped Topology
namespace LevyIntegration.Ito

set_option maxHeartbeats 1200000 in
/-- Change of variables for a path obtained by taking the difference of two cumulative
integrals. At jumps the coefficient is the spatial secant between the left and right states. -/
theorem timePrimitive_change_of_variables_two {A : Type*} [MeasurableSpace A]
    {τ : A → ℝ} (hτ : Measurable τ) {ν μ : Measure A} {j k : A → ℝ} (hj : Measurable j) (hk : Measurable k)
    (hjν : Integrable j ν) (hjμ : Integrable k μ) {T : ℝ} (hT : 0 < T) (V : WindowItoTest T)
    {X Xm : ℝ → ℝ}
    (hX : ∀ s, X s = timePrimitive τ ν j s - timePrimitive τ μ k s)
    (hL : ∀ s, Xm s = timePrelimit τ ν j s - timePrelimit τ μ k s) :
    V.v T (X T) - V.v 0 (X 0) =
      (∫ s in Ioc 0 T, V.vs s (Xm s)) +
      (∫ z in τ ⁻¹' Ioc 0 T, V.secant (τ z) (Xm (τ z)) (X (τ z)) * j z ∂ν) -
      (∫ z in τ ⁻¹' Ioc 0 T, V.secant (τ z) (Xm (τ z)) (X (τ z)) * k z ∂μ) := by
  let D := fun l r => V.secant r (X l) (X r)
  have hleft (s : ℝ) : Tendsto X (𝓝[<] s) (𝓝 (Xm s)) := by
    rw [funext hX,hL]
    exact (timePrimitive_left hτ hjν s).sub (timePrimitive_left hτ hjμ s)
  have hright (s : ℝ) : Tendsto X (𝓝[≥] s) (𝓝 (X s)) := by
    rw [funext hX]
    exact (timePrimitive_right hτ hjν s).sub (timePrimitive_right hτ hjμ s)
  have spatial (σ : Measure A) {j : A → ℝ} (hj : Measurable j) (hi : Integrable j σ) :
      Tendsto (fun n => ∑ i ∈ Finset.range (n+1), ∫ z in τ ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1)),
        D (itoNode T n i) (itoNode T n (i+1)) * j z ∂σ) atTop
        (𝓝 (∫ z in τ ⁻¹' Ioc 0 T, V.secant (τ z) (Xm (τ z)) (X (τ z)) * j z ∂σ)) := by
    apply grid_cell_integrals_tendsto (ν := σ) (F := fun l r z => D l r * j z)
      (g := fun z => V.secant (τ z) (Xm (τ z)) (X (τ z)) * j z) hτ hT (hi.norm.const_mul V.bound).integrableOn
      (fun _ _ => measurable_const.mul hj)
    · intro l _ r hr z _
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (V.norm_secant hr _ _) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem (μ := σ) (hτ (measurableSet_Ioc (a := 0) (b := T)))] with z hz
      intro l r hl hr _ hmem
      exact (V.tendsto_secant (show τ z ∈ Icc 0 T from ⟨hz.1.le,hz.2⟩) (tendsto_nhds_of_tendsto_nhdsWithin hr)
        ((hleft _).comp hl) ((hright _).comp hr) hmem).mul_const _
  have temporal : Tendsto (fun n => ∑ i ∈ Finset.range (n+1),
      ∫ s in Ioc (itoNode T n i) (itoNode T n (i+1)), V.vs s (X (itoNode T n i))) atTop
      (𝓝 (∫ s in Ioc 0 T, V.vs s (Xm s))) := by
    apply grid_cell_integrals_tendsto (τ := id) measurable_id hT
      (w := fun _ => V.bound) (F := fun l _ s => V.vs s (X l))
    · exact integrableOn_const (by simp)
    · intro l r
      exact V.meas_vs.comp (measurable_id.prodMk measurable_const)
    · intro l hl r hr s hs
      exact V.bound_vs s hs _
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with s hs
      intro l r hl _ _ _
      exact (V.cont_vs s hs).continuousAt.tendsto.comp ((hleft _).comp hl)
  have htotal := (temporal.add (spatial ν hj hjν)).sub (spatial μ hk hjμ)
  apply tendsto_nhds_unique (l := atTop (α := ℕ)) tendsto_const_nhds
  apply htotal.congr
  intro n
  let u := itoNode T n
  change ((∑ i ∈ Finset.range (n+1), _) + (∑ i ∈ Finset.range (n+1), _)) - (∑ i ∈ Finset.range (n+1), _) = _
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range (n+1), (V.v (u (i+1)) (X (u (i+1))) - V.v (u i) (X (u i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hiL := itoNode_mem hT hi'.le
      have hiR := itoNode_mem hT hi'
      have hlr : u i ≤ u (i+1) := (itoNode_mono hT n).monotone (Nat.le_succ i)
      have eν := timePrimitive_sub hτ hjν hlr
      have eμ := timePrimitive_sub hτ hjμ hlr
      have e : (∫ z in τ ⁻¹' Ioc (u i) (u (i+1)), j z ∂ν) -
          (∫ z in τ ⁻¹' Ioc (u i) (u (i+1)), k z ∂μ) = X (u (i+1)) - X (u i) := by
        rw [hX,hX]
        linarith
      have es := V.secant_mul_sub hiR (X (u i)) (X (u (i+1)))
      change (∫ s in Ioc (u i) (u (i+1)), V.vs s (X (u i))) +
        (∫ z in τ ⁻¹' Ioc (u i) (u (i+1)), D (u i) (u (i+1)) * j z ∂ν) -
        (∫ z in τ ⁻¹' Ioc (u i) (u (i+1)), D (u i) (u (i+1)) * k z ∂μ) = _
      rw [V.time_increment _ hiL _ hiR hlr,integral_const_mul,integral_const_mul]
      change V.v (u (i+1)) (X (u i)) - V.v (u i) (X (u i)) + _ - _ = _
      rw [add_sub_assoc,← mul_sub,e]
      dsimp only [D]
      rw [es]
      ring
    _ = _ := by simpa [u] using Finset.sum_range_sub (fun i => V.v (u i) (X (u i))) (n+1)

/-- Change of variables for a path obtained by taking the difference of two cumulative
integrals. At jumps the coefficient is the spatial secant between the left and right states. -/
theorem timePrimitive_change_of_variables {A : Type*} [MeasurableSpace A]
    {τ : A → ℝ} (hτ : Measurable τ) {ν μ : Measure A} {j : A → ℝ} (hj : Measurable j)
    (hjν : Integrable j ν) (hjμ : Integrable j μ) {T : ℝ} (hT : 0 < T) (V : WindowItoTest T)
    {X Xm : ℝ → ℝ}
    (hX : ∀ s, X s = timePrimitive τ ν j s - timePrimitive τ μ j s)
    (hL : ∀ s, Xm s = timePrelimit τ ν j s - timePrelimit τ μ j s) :
    V.v T (X T) - V.v 0 (X 0) =
      (∫ s in Ioc 0 T, V.vs s (Xm s)) +
      (∫ z in τ ⁻¹' Ioc 0 T, V.secant (τ z) (Xm (τ z)) (X (τ z)) * j z ∂ν) -
      (∫ z in τ ⁻¹' Ioc 0 T, V.secant (τ z) (Xm (τ z)) (X (τ z)) * j z ∂μ) :=
  timePrimitive_change_of_variables_two hτ hj hj hjν hjμ hT V hX hL

end LevyIntegration.Ito
