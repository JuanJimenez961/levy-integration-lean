module

public import LevyIntegration.Gaussian.Extension
public import LevyIntegration.Variance.Colored.Examples
import all LevyIntegration.Variance.Test

@[expose] public section

/-! # Gaussian laws and common-time covariance of spatial tests -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {κ φ ψ : Space d → ℝ}
    {t s : ℝ≥0} {I J : Ω → ℝ}

theorem Integral.test_law (hi : W.Integral (upTo t (testField φ)) I) (hp : Measurable φ) :
    P.map I = gaussianReal 0 (Real.toNNReal ((t:ℝ) * ∫ x, φ x ^ 2)) := by
  rw [timed_test] at hi
  have he := hi.gaussian (timed_meas hp t)
  simpa only [sq,timed_product,min_self] using he

theorem Integral.test_covariance (hi : W.Integral (upTo t (testField φ)) I)
    (hj : W.Integral (upTo s (testField ψ)) J) :
    (∫ ω, I ω * J ω ∂P) = min (t:ℝ) (s:ℝ) * ∫ x, φ x * ψ x := by
  let _ := ξ.isProbability
  rw [timed_test] at hi hj
  rw [hi.covariance hj, ← timed_product]
  simpa only [deterministic,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
    integral_fun_fst (μ := base d) (ν := P) (fun z => timed t φ z * timed s ψ z)

theorem test_exists (W : ξ.GaussianWhite) (hp : Measurable φ) (hφ : MemLp φ 2) :
    ∃ X : ℝ≥0 → Ω → ℝ, ∀ t, W.rule.Extension (upTo t (testField φ)) (X t) ∧
      P.map (X t) = gaussianReal 0 (Real.toNNReal ((t:ℝ) * ∫ x, φ x ^ 2)) := by
  have ha t := (ξ.testField_predictable hp).upTo t
  have he t := ξ.testField_energy hp hφ t
  choose X hx using fun t => W.exists_integral (ha t) (he t)
  exact ⟨X,fun t => ⟨(W.extension_iff (ha t) (he t)).mpr (hx t),(hx t).test_law hp⟩⟩

theorem ColoredIntegral.test_value (hi : W.ColoredIntegral κ (upTo t (testField φ)) I) :
    W.Integral (upTo t (testField (spatial κ φ))) I := by
  have he := (W.colored_iff hi.1).mp hi
  rwa [color_upTo,color_testField] at he

theorem colored_test_exists (W : ξ.GaussianWhite) (h : ColorTest κ φ) :
    ∃ X : ℝ≥0 → Ω → ℝ, ∀ t, W.ColoredIntegral κ (upTo t (testField φ)) (X t) ∧
      P.map (X t) = gaussianReal 0 (Real.toNNReal ((t:ℝ) * ∫ x, spatial κ φ x ^ 2)) := by
  choose X hx using fun t => W.exists_colored (h.domain ξ t)
  exact ⟨X,fun t => ⟨hx t,(hx t).test_value.test_law h.transformed⟩⟩

theorem ColoredIntegral.test_covariance (hi : W.ColoredIntegral κ (upTo t (testField φ)) I)
    (hj : W.ColoredIntegral κ (upTo s (testField ψ)) J) :
    (∫ ω, I ω * J ω ∂P) = min (t:ℝ) (s:ℝ) * ∫ x, spatial κ φ x * spatial κ ψ x :=
  hi.test_value.test_covariance hj.test_value

end LevyIntegration.Noise.GaussianWhite
