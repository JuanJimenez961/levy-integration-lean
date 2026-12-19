module

public import LevyIntegration.Variance.Colored.Test
public import LevyIntegration.Variance.Process

@[expose] public section

/-!
# Time localization and colored integration

Spatial convolution commutes with multiplication by a stochastic interval.
This transfers stopping and the square-integrable martingale property of
the white integral to colored fields.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {κ : Space d → ℝ} {H : Field d Ω}
    {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

structure LocalColorDomain (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) : Prop where
  kernel : Measurable κ
  predictable : ξ.Predictable H
  convolution : Convolvable κ H P
  finite : LocallySquareIntegrable (color κ H) P

theorem LocalColorDomain.transformed (h : ξ.LocalColorDomain κ H) :
    ξ.Predictable (color κ H) := h.predictable.color h.kernel

theorem LocalColorDomain.restrict (h : ξ.LocalColorDomain κ H) (t : ℝ≥0) :
    ξ.ColorDomain κ (upTo t H) := by
  refine ⟨h.kernel, h.predictable.upTo t, ?_, ?_⟩
  · filter_upwards [h.convolution] with z hz
    by_cases ht : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
    · simpa only [upTo, indicator, mem_ofPred_eq, ht, and_self, ↓reduceIte] using hz
    · simp [upTo, indicator, ht]
  · rw [color_upTo]
    exact h.finite t

theorem LocalColorDomain.stopped (h : ξ.LocalColorDomain κ H) (hτ : IsStoppingTime ξ.F τ) :
    ξ.LocalColorDomain κ (stopAt τ H) := by
  refine ⟨h.kernel,h.predictable.stopAt hτ,?_,?_⟩
  · filter_upwards [h.convolution] with z hz
    by_cases ht : 0 < z.1.1 ∧ (z.1.1.toNNReal : WithTop ℝ≥0) ≤ τ z.2
    · simpa only [stopAt, indicator, mem_ofPred_eq, ht, and_self, ↓reduceIte] using hz
    · simp only [stopAt, indicator, mem_ofPred_eq, ite_eq_right ht, zero_mul]
      exact integrable_zero _ _ _
  · rw [color_stopAt]
    intro t
    refine ne_top_of_le_ne_top (h.finite t) (lintegral_mono fun ω => lintegral_mono fun y => ?_)
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    classical
    unfold upTo stopAt
    simp only [indicator_apply]
    split_ifs <;> simp

structure ColoredProcess (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω)
    (X : ℝ≥0 → Ω → ℝ) : Prop where
  white : ξ.White
  domain : ξ.LocalColorDomain κ H
  integral : ξ.IsIntegralProcess (color κ H) X

theorem ColoredProcess.at_time (h : ξ.ColoredProcess κ H X) (t : ℝ≥0) :
    ξ.ColoredIntegral κ (upTo t H) (X t) := by
  refine ⟨h.white,h.domain.restrict t,?_⟩
  rw [color_upTo]
  exact h.integral t

theorem ColoredProcess.martingale (h : ξ.ColoredProcess κ H X) :
    Martingale X ξ.F P :=
  h.white.martingale h.domain.transformed h.domain.finite h.integral

theorem ColoredProcess.square_martingale (h : ξ.ColoredProcess κ H X) :
    Martingale (fun t ω => X t ω ^ 2 - ξ.varianceProcess (color κ H) t ω) ξ.F P :=
  h.white.square_martingale h.domain.transformed h.domain.finite h.integral

theorem ColoredProcess.stopped (h : ξ.ColoredProcess κ H X) (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.ColoredProcess κ (stopAt τ H) (stoppedProcess X τ) := by
  refine ⟨h.white, h.domain.stopped hτ, ?_⟩
  rw [color_stopAt]
  exact h.integral.stopped h.domain.transformed hτ hr

theorem White.colored_process_exists (hw : ξ.White) (h : ξ.LocalColorDomain κ H) :
    ∃ X, ξ.ColoredProcess κ H X ∧ Martingale X ξ.F P ∧ ∀ t, MemLp (X t) 2 P := by
  obtain ⟨X,hX,hm,hL⟩ := hw.exists_martingale h.transformed h.finite
  exact ⟨X,⟨hw,h,hX⟩,hm,hL⟩

/-- A single càdlàg martingale represents the colored integral at all times.
For each stopping time its stopped process integrates the stopped field. -/
theorem White.colored_cadlag (hw : ξ.White) (h : ξ.LocalColorDomain κ H) :
    ∃ X, ξ.ColoredProcess κ H X ∧ Martingale X ξ.F P ∧
      (∀ t, MemLp (X t) 2 P) ∧ (∀ ω, IsCadlag fun t => X t ω) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
        ξ.ColoredProcess κ (stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨X,hX,_,hr⟩ := (hw.locally_admissible h.transformed h.finite).exists_cadlag h.transformed
  have hx : ξ.ColoredProcess κ H X := ⟨hw,h,hX⟩
  exact ⟨X,hx,hx.martingale,fun t => (hx.at_time t).memLp,hr,
    fun _ hτ => hx.stopped hτ (Eventually.of_forall fun ω => (hr ω).isRightContinuous)⟩

/-- At each stopping time the identity holds outside one null set for all times. -/
theorem ColoredProcess.stopped_indistinguishable (hx : ξ.ColoredProcess κ H X)
    (hτ : IsStoppingTime ξ.F τ) (hy : ξ.ColoredProcess κ (stopAt τ H) Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess X τ t ω = Y t ω := by
  have h := hy.integral
  rw [color_stopAt] at h
  exact hx.integral.stopped_indistinguishable hx.domain.transformed hτ h hr hs

/-- A spatial test gives a càdlàg square-integrable colored martingale. -/
theorem White.colorTest_cadlag (hw : ξ.White) {φ : Space d → ℝ} (h : ColorTest κ φ) :
    ∃ X, ξ.ColorValue κ φ X ∧ Martingale X ξ.F P ∧
      (∀ t, MemLp (X t) 2 P) ∧ ∀ ω, IsCadlag fun t => X t ω := by
  obtain ⟨X,hX,hm,he,hr⟩ := hw.test_cadlag h.transformed h.square
  exact ⟨X,⟨hw,h,hX⟩,hm,he,hr⟩

/-- The terminal value at a finite stopping time is a general integral.
Its second moment need not be finite when the stopping time is unbounded. -/
theorem ColoredProcess.stoppedValue (hx : ξ.ColoredProcess κ H X)
    (hτ : IsStoppingTime ξ.F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.IsIntegral (color κ (stopAt τ H)) (MeasureTheory.stoppedValue X τ) := by
  rw [color_stopAt]
  exact hx.integral.stoppedValue hx.domain.transformed hτ hf hr

end LevyIntegration.Noise
