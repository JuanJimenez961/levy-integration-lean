module

public import LevyIntegration.Variance.Colored.Basic
public import LevyIntegration.Variance.Test

@[expose] public section

/-!
# Spatial test functions

The admissibility assumption is on the transformed test function φ ∗ κ.
All times use the same Lévy white noise. The covariance is given by the
inner product in the spatial L² space.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {κ φ ψ : Space d → ℝ} {H : Field d Ω}
    {X Y : ℝ≥0 → Ω → ℝ}

/-- Test domain for the convolution construction of Balan and Jiménez. -/
structure ColorTest (κ φ : Space d → ℝ) : Prop where
  kernel : Measurable κ
  test : Measurable φ
  defined : ∀ᵐ y, Integrable (fun x => φ x * κ (y - x))
  square : MemLp (spatial κ φ) 2

theorem ColorTest.transformed (h : ColorTest κ φ) : Measurable (spatial κ φ) :=
  LevyIntegration.spatial_measurable h.kernel h.test

omit [MeasurableSpace Ω] in
theorem color_upTo (κ : Space d → ℝ) (H : Field d Ω) (t : ℝ≥0) :
    color κ (upTo t H) = upTo t (color κ H) :=
  color_indicator κ H {z | 0 < z.1 ∧ z.1 ≤ (t : ℝ)}

omit [MeasurableSpace Ω] in
theorem color_stopAt (κ : Space d → ℝ) (H : Field d Ω) (τ : Ω → WithTop ℝ≥0) :
    color κ (stopAt τ H) = stopAt τ (color κ H) :=
  color_indicator κ H {z | 0 < z.1 ∧ (z.1.toNNReal : WithTop ℝ≥0) ≤ τ z.2}

omit [MeasurableSpace Ω] in
theorem color_testField (κ φ : Space d → ℝ) :
    color κ (testField (Ω := Ω) φ) = testField (spatial κ φ) := rfl

theorem ColorTest.domain (h : ColorTest κ φ) (ξ : Noise d P) (t : ℝ≥0) :
    ξ.ColorDomain κ (upTo t (testField φ)) := by
  let _ := ξ.isProbability
  refine ⟨h.kernel, (testField_predictable ξ h.test).upTo t, ?_, ?_⟩
  · have hy : ∀ᵐ z ∂(base d).prod P, Integrable (fun x => φ x * κ (z.1.2 - x)) :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h.defined)
    filter_upwards [hy] with z hz
    by_cases ht : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
    · simpa only [upTo, indicator, mem_ofPred_eq, ht, and_self, ↓reduceIte, testField] using hz
    · simp [upTo, indicator, ht]
  · rw [color_upTo, color_testField]
    exact testField_energy ξ h.transformed h.square t

/-- The colored noise X_t(φ) evaluated at a deterministic test function. -/
def ColorValue (ξ : Noise d P) (κ φ : Space d → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ξ.White ∧ ColorTest κ φ ∧ ξ.IsIntegralProcess (testField (spatial κ φ)) X

theorem White.colorValue_exists (hw : ξ.White) (h : ColorTest κ φ) :
    ∃ X, ξ.ColorValue κ φ X := by
  obtain ⟨X,hX⟩ := hw.test_process_exists h.transformed h.square
  exact ⟨X,hw,h,hX⟩

theorem ColorValue.integral (hx : ξ.ColorValue κ φ X) (t : ℝ≥0) :
    ξ.ColoredIntegral κ (upTo t (testField φ)) (X t) := by
  refine ⟨hx.1, hx.2.1.domain ξ t, ?_⟩
  rw [color_upTo, color_testField]
  exact hx.2.2 t

theorem ColorValue.covariance (hx : ξ.ColorValue κ φ X) (hy : ξ.ColorValue κ ψ Y)
    (t s : ℝ≥0) :
    (∫ ω, X t ω * Y s ω ∂P) = ξ.variance.toReal * min (t:ℝ) (s:ℝ) *
      ∫ x, spatial κ φ x * spatial κ ψ x :=
  hx.1.test_covariance hx.2.1.transformed hy.2.1.transformed hx.2.1.square
    hy.2.1.square (hx.2.2 t) (hy.2.2 s)

end LevyIntegration.Noise
