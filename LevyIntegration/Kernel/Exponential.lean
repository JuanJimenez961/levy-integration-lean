module

public import LevyIntegration.Kernel.Bracket
public import LevyIntegration.DaniellCalculus.Solution

@[expose] public section

/-! # Doléans–Dade product and uniqueness for an arbitrary predictable kernel -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}
open Exponential

structure SolvesExponential (B : ξ.KernelModel) (H : Field d Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : B.IsProcess (lag d Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

theorem normalized_equation (B : ξ.KernelModel) :
    B.normalizedRule.SolvesExponential (H / B.normalizer) Y ↔ B.SolvesExponential H Y := by
  have he : lag d Y * (H/B.normalizer) = (lag d Y * H) / B.normalizer :=
    funext fun _ => (mul_div_assoc _ _ _).symm
  constructor
  · intro hy
    exact ⟨B.normalized_process.mp (he ▸ hy.equation),hy.right⟩
  intro hy
  exact ⟨by rw [he]; exact B.normalized_process.mpr hy.equation,hy.right⟩

def doleansDade (B : ξ.KernelModel) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :=
  SimpleRule.doleansDade (B.matrix (fun _ : Unit => H)) X

theorem IsProcess.doleansDade_equation (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.SolvesExponential H (B.doleansDade H X) :=
  B.normalized_equation.mp ((B.normalized_process.mpr hx).doleansDade_equation
    B.normalized_regular hr (matrix_represents (fun _ : Unit => hx) (fun _ => hr)))

theorem IsProcess.doleansDade_formula (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
      Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
      Multipliable (fun s => ddFactor (j s)) ∧
      B.doleansDade H X t ω =
        Real.exp (X t ω - bracket (B.σ*H) (B.σ*H) t ω / 2) * ∏' s, ddFactor (j s) ∧
      (B.doleansDade H X t ω = 0 ↔ ∃ s, j s = -1) := by
  have hx' := B.normalized_process.mpr hx
  have h := hx'.doleansDade_formula B.normalized_regular hr (B.matrix (fun _ : Unit => H))
  have e := globalBracket_spec (fun _ : Unit => B.diffusion_pred.mul hx.predictable)
    (fun _ => hx.locally.energy hx.predictable)
  filter_upwards [h,e,hx'.initial] with ω hh he h₀
  intro t
  change X 0 ω = 0 at h₀
  simpa only [doleansDade,matrix,h₀,sub_zero,(he () ()).2 t] using hh t

theorem SolvesExponential.unique (hy : B.SolvesExponential H Y) (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = B.doleansDade H X t ω :=
  (B.normalized_equation.mpr hy).unique (B.normalized_equation.mpr (hx.doleansDade_equation hr))
    B.normalized_regular (hx.predictable.div B.normalizer_pred)
    ((B.normalized_local hx.predictable).mpr hx.locally)

theorem exists_unique_doleansDade (B : ξ.KernelModel) (hp : ξ.Predictable H)
    (ha : B.LocallyAdmissible H) :
    ∃ X, B.IsProcess H X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      B.SolvesExponential H (B.doleansDade H X) ∧
      ∀ Y, B.SolvesExponential H Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = B.doleansDade H X t ω := by
  obtain ⟨X,hx,_,_,hc,_⟩ := (B.full_process_criterion hp).mpr ha
  have hr := ae_of_all P fun ω => (hc ω).isRightContinuous
  exact ⟨X,hx,hc,hx.doleansDade_equation hr,fun _ hy => hy.unique hx hr⟩

end KernelModel
end LevyIntegration.Noise
