module

public import LevyIntegration.Estimates.Drift

@[expose] public section

/-! # Removing the ordinary drift integral from the stochastic process -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open MaximalInequality
variable {s : ℝ≥0}

def residualProcess (ξ : Noise d P) (q : ℝ) (H : Field d Ω) :=
  ξ.driftPart H - (ξ.normalizedNoise q).driftPart H

theorem IsIntegralProcess.normalized (hx : ξ.IsIntegralProcess H X)
    (hu : (ξ.normalizedNoise q).LocallyAdmissible H) :
    (ξ.normalizedNoise q).IsIntegralProcess H (X - ξ.residualProcess q H) := by
  intro t
  refine ⟨hu t,?_⟩
  rw [tendstoInMeasure_iff_norm]
  have hi := tendstoInMeasure_iff_norm.mp (hx t).2
  intro ε hε
  have he (n : ℕ) (ω : Ω) :
      (ξ.normalizedNoise q).approx (upTo t H) n ω - (X - ξ.residualProcess q H) t ω =
        ξ.approx (upTo t H) n ω - X t ω := by
    simp only [approx,residualProcess,driftPart,Pi.sub_apply,normalizedNoise,intensity]
    ring
  simp_rw [he]
  exact hi ε hε

theorem residualProcess_ae (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H)
    (hu : (ξ.normalizedNoise q).LocallyAdmissible H) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ξ.residualProcess q H s ω =
      ∫ y, ξ.residualRate q * upTo s H (y,ω) ∂base d := by
  filter_upwards [(hp.upTo s).finite (ha s),((hp.normalized q).upTo s).finite (hu s)]
    with ω h₁ h₂
  simp only [residualProcess,Pi.sub_apply,driftPart,← drift_sub_normalized]
  exact (integral_sub h₁.1 h₂.1).symm

theorem residualProcess_continuous (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H)
    (hu : (ξ.normalizedNoise q).LocallyAdmissible H) :
    ∀ᵐ ω ∂P, Continuous (fun s => ξ.residualProcess q H s ω) := by
  filter_upwards [ha.drift_continuous hp,hu.drift_continuous (hp.normalized q)] with ω h₁ h₂
  exact h₁.sub h₂

theorem residualProcess_maximal (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H)
    (hu : (ξ.normalizedNoise q).LocallyAdmissible H) (t : ℝ≥0) (hp' : 0 < p) :
    (∫⁻ ω, runningSup (ξ.residualProcess q H) t ω ^ p ∂P) ≤
      ∫⁻ ω, ξ.residualMass q (upTo t H) ω ^ p ∂P := by
  have hc := residualProcess_continuous hp ha hu
  refine lintegral_mono_ae (runningSup_rpow_le_ae hp'
    (hc.mono fun ω h _ => h.continuousWithinAt) ?_)
  intro s hs
  filter_upwards [residualProcess_ae hp ha hu s] with ω hω
  rw [hω]
  apply ENNReal.rpow_le_rpow _ hp'.le
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  simp only [eNorm_mul,Real.eNorm_eq_ofReal_abs]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (abs_upTo_le hs H _))

end LevyIntegration.Noise
