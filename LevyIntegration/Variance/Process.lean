module

public import LevyIntegration.Process
public import LevyIntegration.Variance.Bracket
public import LevyIntegration.Variance.Test

@[expose] public section

/-!
# A càdlàg version of the white integral

Local square integrability suffices. The process and its compensated square
are martingales on the whole time axis.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω} {φ : Space d → ℝ}

theorem White.cadlag_martingale (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) :
    ∃ X, ξ.IsIntegralProcess H X ∧ Martingale X ξ.F P ∧ (∀ t, MemLp (X t) 2 P) ∧
      (∀ ω, IsCadlag fun t => X t ω) ∧
      Martingale (fun t ω => X t ω ^ 2 - ξ.varianceProcess H t ω) ξ.F P ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
        ξ.IsIntegralProcess (stopAt τ H) (stoppedProcess X τ) := by
  obtain ⟨X,hX,_,hr,hs⟩ := (hw.locally_admissible hH hE).exists_cadlag_stopped hH
  exact ⟨X,hX,hw.martingale hH hE hX,hw.memLp_process hH hE hX,hr,
    hw.square_martingale hH hE hX,hs⟩

theorem White.test_cadlag (hw : ξ.White) (hp : Measurable φ) (hφ : MemLp φ 2) :
    ∃ X, ξ.IsIntegralProcess (testField φ) X ∧ Martingale X ξ.F P ∧
      (∀ t, MemLp (X t) 2 P) ∧ ∀ ω, IsCadlag fun t => X t ω := by
  obtain ⟨X,hX,hm,he,hr,_⟩ :=
    hw.cadlag_martingale (testField_predictable ξ hp) (testField_energy ξ hp hφ)
  exact ⟨X,hX,hm,he,hr⟩

end LevyIntegration.Noise
