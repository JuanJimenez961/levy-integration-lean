module

public import LevyIntegration.DaniellCalculus.Riemann

@[expose] public section

/-! # Quadratic variation of a general space-time Daniell integral

The candidate is the square minus twice the integral of the left limit.
The maximum prefix error converges to zero in probability without any
distributional assumption on the integrator.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

/-- X² − X₀² − 2∫ X₋ dX, with the last integral represented by Z. -/
def quadraticPath (X Z : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) :=
  realPath X ω s ^ 2 - X 0 ω ^ 2 - 2 * realPath Z ω s

omit m in
theorem quadraticPath_cadlag {ω : Ω} (hx : IsCadlag (fun t => X t ω))
    (hz : IsCadlag (fun t => Z t ω)) : IsCadlag (quadraticPath X Z ω) :=
  ((realPath_cadlag hx).continuous_comp
    (show Continuous (fun x : ℝ => x^2-X 0 ω^2) by fun_prop)).sub
      ((realPath_cadlag hz).continuous_comp (continuous_const.mul continuous_id))

theorem IsProcess.gridVariation (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hz : D.IsProcess (lag d X * H) Z)
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) (hT : 0 < T) :
    GridVariation P T (realPath X) (quadraticPath X Z) := by
  rw [GridVariation,tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim := hx.left_sums_ucp h (hx.adapted h.continuous h.adapted)
    (hx.cadlag h hr) hz hs hT (show 0 < ε/3 by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => measure_mono ?_
  intro ω hω
  obtain ⟨r,hr,he⟩ := (Finset.range (n+2)).exists_mem_eq_sup
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun r => ‖qsum T (realPath X ω) n r - quadraticPath X Z ω (itoNode T n r)‖₊)
  refine ⟨r,Nat.le_of_lt_succ (Finset.mem_range.mp hr),?_⟩
  simp only [mem_ofPred_eq,sub_zero,prefixError,he,coe_nnNorm,norm_norm] at hω
  simp only [qsum_leftSum,quadraticPath,Real.norm_eq_abs] at hω
  have heq : realPath X ω (itoNode T n r)^2 - X 0 ω^2 - 2 * leftSum T X X n r ω -
      (realPath X ω (itoNode T n r)^2 - X 0 ω^2 - 2 * realPath Z ω (itoNode T n r)) =
      -(2 * (leftSum T X X n r ω - realPath Z ω (itoNode T n r))) := by ring
  rw [heq,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hω
  linarith

theorem IsProcess.exists_variation (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ Z, D.IsProcess (lag d X * H) Z ∧ (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ T, 0 < T → GridVariation P T (realPath X) (quadraticPath X Z) := by
  obtain ⟨Z,hz,hc⟩ := hx.exists_lag h (hx.adapted h.continuous h.adapted) (hx.cadlag h hr)
  exact ⟨Z,hz,hc,fun _ hT => hx.gridVariation h hr hz
    (ae_of_all _ fun ω => (hc ω).isRightContinuous) hT⟩

end SimpleRule
end LevyIntegration.Noise
