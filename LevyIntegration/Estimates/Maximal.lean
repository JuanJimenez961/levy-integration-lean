module

public import LevyIntegration.Estimates.Energy

@[expose] public section

/-! # Explicit L² and fractional estimates for the running supremum -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

open MaximalInequality
variable {F : ST d × Ω → ℝ≥0∞} {K : ℝ≥0∞} {p q : ℝ} {t : ℝ≥0}

open GaussianWhite
variable {B : ξ.MixedBasis} {W : ξ.GaussianWhite} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

theorem doob_two (hm : Martingale X ξ.F P) (he : ∀ s, MemLp (X s) 2 P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ (2:ℝ) ∂P) ≤ 4 * ∫⁻ ω, ‖X t ω‖ₑ ^ (2:ℝ) ∂P := by
  have := ξ.isProbability
  have h := doob (by norm_num : (1:ℝ) < 2) hm (by simpa using he) hr t
  norm_num [Real.rpow_two] at h ⊢
  exact h

theorem GaussianWhite.IsProcess.maximal_L2 (hx : W.IsProcess H X)
    (he : LocallySquareIntegrable H P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ (2:ℝ) ∂P) ≤ 4 * fieldEnergy (upTo t H) P := by
  rw [← (hx.integral he t).energy_eq]
  exact doob_two (hx.martingale he) (fun s => (hx.integral he s).memLp) hr t

theorem MixedBasis.IsProcess.maximal_L2 (hx : B.IsProcess H X) (hw : ξ.White)
    (he : LocallySquareIntegrable H P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ (2:ℝ) ∂P) ≤
      4 * (ENNReal.ofReal B.varianceRate * fieldEnergy (upTo t H) P) := by
  rw [← (hx.value t).energy_eq hw (he t)]
  exact doob_two (hx.martingale hw he) (hx.memLp hw he) hr t

theorem IsIntegralProcess.maximal_L2 (hx : ξ.IsIntegralProcess H X)
    (hw : ξ.White) (hp : ξ.Predictable H) (he : LocallySquareIntegrable H P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ (2:ℝ) ∂P) ≤
      4 * (ξ.variance * fieldEnergy (upTo t H) P) := by
  rw [← hw.energy_eq (hp.upTo t) (he t) (hx t)]
  exact doob_two (hw.martingale hp he hx) (hw.memLp_process hp he hx) hr t

theorem GaussianWhite.IsProcess.maximal_fractional (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) (hp : 0 < p) (hp' : p < 2) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (1 + ENNReal.ofReal (1 / (1-p/2))) *
      ∫⁻ ω, pathEnergy (upTo t H) ω ^ (p/2) ∂P := by
  simpa only [one_mul,past_energy] using (hx.stoppedMoment hr t).maximal hr hp hp'

theorem MixedBasis.IsProcess.maximal_fractional (hx : B.IsProcess H X) (hw : ξ.White)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (t : ℝ≥0) (hp : 0 < p) (hp' : p < 2) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤
      (1 + ENNReal.ofReal B.varianceRate * ENNReal.ofReal (1 / (1-p/2))) *
        ∫⁻ ω, pathEnergy (upTo t H) ω ^ (p/2) ∂P := by
  simpa only [past_energy] using (hx.stoppedMoment hw hr t).maximal hr hp hp'

theorem IsIntegralProcess.maximal_fractional (hx : ξ.IsIntegralProcess H X) (hw : ξ.White)
    (ha : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (t : ℝ≥0) (hp : 0 < p) (hp' : p < 2) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (1 + ξ.variance * ENNReal.ofReal (1 / (1-p/2))) *
      ∫⁻ ω, pathEnergy (upTo t H) ω ^ (p/2) ∂P := by
  simpa only [past_energy] using (hx.stoppedMoment hw ha hr t).maximal hr hp hp'

end LevyIntegration.Noise
