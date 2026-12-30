module

public import LevyIntegration.Estimates.Orthogonal
public import LevyIntegration.Estimates.Limit
public import LevyIntegration.Quadratic.White

@[expose] public section

/-! # Orthogonality of the Gaussian process to retained marked integrals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

theorem RealPredictable.markCutoff_gridBV (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) (hT : 0 < T) (j : ℕ) :
    ∀ᵐ ω ∂P, GridBV T (realPath (ξ.markCutoff R j) ω) := by
  have h₁ := retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) j hf
  have h := hp.truncate j
  filter_upwards [h.integrable_path h₁,h.integrable_sample h₁] with ω hi hs
  have he : realPath (ξ.markCutoff R j) ω =
      cumulative markTime (ξ.N ω) (retain R j ω) -
      cumulative markTime ξ.intensity (retain R j ω) := by
    funext t
    simp only [realPath,markCutoff,centered,Noise.markUpTo,integral_indicator
      (measurable_markTime measurableSet_Ioc),timeInterval_toNNReal,Pi.sub_apply,cumulative]
  rw [he]
  exact (cumulative_gridBV measurable_markTime hs hT).sub
    (cumulative_gridBV measurable_markTime hi hT)

namespace GaussianWhite

theorem IsProcess.expected_bracket (hx : W.IsProcess H X) (he : LocallySquareIntegrable H P)
    (t : ℝ≥0) : (∫ ω, bracket H H t ω ∂P) = ∫ ω, X t ω ^ 2 ∂P := by
  have := ξ.isProbability
  have hi := hx.integral he t
  have hl := he.memLp_two hx.predictable t
  simp only [sq]
  have hm : Integrable (fun z => upTo t H z * upTo t H z) ((base d).prod P) := hl.integrable_mul hl
  rw [hi.covariance hi,integral_prod_symm _ hm]
  rfl

theorem IsProcess.orthogonal_cutoff (hx : W.IsProcess H X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (he : LocallySquareIntegrable H P)
    (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (t : ℝ≥0) (j : ℕ) : (∫ ω, X t ω * ξ.markCutoff R j t ω ∂P) = 0 := by
  have := ξ.isProbability
  rcases eq_or_lt_of_le (show 0 ≤ (t:ℝ) from t.property) with h|h
  · have ht : t = 0 := NNReal.eq_iff.mpr h.symm
    rw [ht]
    apply integral_eq_zero_of_ae
    filter_upwards [hx.zero] with ω hu
    simp [show X 0 ω = 0 from hu]
  have hl := orthogonal_gridBV h (hx.martingale he) (hp.cutoff_martingale hf j)
    (fun u => (hx.integral he u).memLp) (fun u => (hp.compensated_cutoff hf j u).memLp_two)
    hc (hp.markCutoff_gridBV hf h j) (hx.gridVariation (hc.mono fun _ hh => hh.isRightContinuous) h)
    (bracket_integrable hx.predictable hx.predictable he he _) (hx.expected_bracket he _)
  simpa only [Real.toNNReal_coe] using hl

end GaussianWhite
end LevyIntegration.Noise
