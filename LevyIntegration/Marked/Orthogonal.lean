module

public import LevyIntegration.Marked.Martingale
public import LevyIntegration.Gaussian.Localization
public import LevyIntegration.Estimates.Product

@[expose] public section

/-! # Common localization of Gaussian and marked martingales -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
open ProbabilityTheory GaussianWhite

variable {W : ξ.GaussianWhite}

/-- The sum is locally square integrable and the product is a local martingale
under exactly the two pathwise energy conditions. -/
theorem GaussianWhite.IsProcess.joint_local (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hy : ξ.IsLocalMarkedIntegral R Y) :
    Locally (fun M => Martingale M ξ.F P ∧ ∀ t, MemLp (M t) 2 P) ξ.F (X+Y) P ∧
      Locally (fun M => Martingale M ξ.F P) ξ.F (X*Y) P := by
  have hl := (energy_localizing hx.predictable hx.finite).min hy.localizing
  let τ := fun n ω => min (budgetTime (energyDensity H) n ω) (ξ.markTimeBudget R n ω)
  let stopped := fun (n : ℕ) (Z : ℝ≥0 → Ω → ℝ) =>
    stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (Z i)) (τ n)
  have hm (n : ℕ) : (Martingale (stopped n (X+Y)) ξ.F P ∧
      ∀ t, MemLp (stopped n (X+Y) t) 2 P) ∧ Martingale (stopped n (X*Y)) ξ.F P := by
    have ht : IsStoppingTime ξ.F (τ n) := hl.isStoppingTime n
    have hX := hx.indicator_stopped ht hr
    have hY := hy.indicator_stopped ht
    have he : LocallySquareIntegrable (stopAt (τ n) H) P :=
      fun _ => indicator_energy (stopAt_square hx.predictable (n := n) fun _ => min_le_left _ _)
    have hf := hy.1.stop_square (τ := τ n) (n := n) (fun _ => min_le_right _ _)
    have h := hY.square_martingale hf
    have hs : stopped n (X+Y) = stopped n X + stopped n Y := by
      funext t ω
      simp only [stopped,stoppedProcess,indicator,Pi.add_apply]
      split <;> simp
    have hp : stopped n (X*Y) = stopped n X * stopped n Y := by
      funext t ω
      simp only [stopped,stoppedProcess,indicator,Pi.mul_apply]
      split <;> simp
    rw [hs,hp]
    exact ⟨⟨(hX.martingale he).add h.1,fun t => ((hX.integral he t).memLp).add (h.2 t)⟩,
      hX.orthogonal_marked he hY.1 hf (hY.compensated hf) hY.2.1⟩
  exact ⟨⟨_,hl,fun n => (hm n).1⟩,⟨_,hl,fun n => (hm n).2⟩⟩

end LevyIntegration.Noise
