module

public import LevyIntegration.Estimates.Combination
public import LevyIntegration.Pair.Process

@[expose] public section

/-! # Maximal power estimates for the mixed basis -/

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

theorem GaussianWhite.pair_maximal_power (W : ξ.GaussianWhite) (h : ξ.MomentAssumptions q)
    (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H G : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, W.PairProcess H G X →
      (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (2:ℝ≥0∞)^p *
        (C * (∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P) +
          gaussianConstant p * ∫⁻ ω, pathEnergy (upTo t G) ω ^ (p/2) ∂P) := by
  obtain ⟨C,hC,hc⟩ := h.maximal_power hp hpq
  refine ⟨C,hC,?_⟩
  intro H G X hx hr t
  obtain ⟨J,Z,hj,hz,hu,rfl⟩ := hx.components
  have hjr := rightContinuous_left hr (ae_of_all _ hu)
  have hzr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω) :=
    ae_of_all _ fun ω _ => (hu ω).continuousWithinAt
  exact (maximal_add_le hp (hj.adapted hx.jumpField) hjr Z t).trans
    (mul_le_mul' le_rfl (add_le_add (hc hx.jumpField hj hjr t)
      (hz.maximal_power hp (hpq.trans h.le_two) hzr t)))

/-- The two powers can differ. No moment of the marks above q is required.
The Gaussian term vanishes when the coefficient is zero, regardless of
the unscaled energy. -/
theorem MixedBasis.maximal_power (B : ξ.MixedBasis) (h : ξ.MomentAssumptions q)
    (hp : 0 < p) (hpq : p ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, B.IsProcess H X →
      (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (2:ℝ≥0∞)^p *
        (C * (∫⁻ ω, ξ.jumpPower q (upTo t H) ω ^ (p/q) ∂P) +
          gaussianConstant p * ∫⁻ ω, pathEnergy (upTo t (B.σ • H)) ω ^ (p/2) ∂P) := by
  obtain ⟨C,hC,hc⟩ := B.white.pair_maximal_power h hp hpq
  exact ⟨C,hC,fun hx => hc (B.pair_process_iff.mp hx)⟩

end LevyIntegration.Noise
