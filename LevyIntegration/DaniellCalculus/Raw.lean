module

public import LevyIntegration.DaniellCalculus.Matrix
public import LevyIntegration.Quadratic.Vector

@[expose] public section

/-! # Automatic raw quadratic covariation of regular Daniell integrals -/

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

theorem IsProcess.add (hx : D.IsProcess H X) (hy : D.IsProcess G Y)
    (hd : D.OrderContinuousOnSimple) : D.IsProcess (H+G) (X+Y) := by
  refine ⟨hx.predictable.add hy.predictable,fun t => ?_⟩
  rw [show upTo t (H+G) = upTo t H + upTo t G from by
    funext z
    simp only [upTo,indicator,Pi.add_apply]
    split <;> simp]
  exact (hx.value t).add (hy.value t) hd (hx.predictable.upTo t) (hy.predictable.upTo t)

theorem IsProcess.variation (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ A, (∀ᵐ ω ∂P, SquareClock (realPath X ω) (A ω)) ∧
      ∀ T, 0 < T → GridVariation P T (realPath X) A := by
  obtain ⟨Z,hz,hc,hg⟩ := hx.exists_variation h hr
  exact ⟨_,hx.squareClock h hr hz (ae_of_all _ fun ω => (hc ω).isRightContinuous),hg⟩

variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι]

/-- A single pathwise matrix measure works at every horizon. No
semimartingale decomposition, grid limit or candidate bracket is input. -/
theorem Regular.exists_bracket (h : D.Regular) (hv : ∀ i, D.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∃ B : Ω → Ito.Bracket ι, ∀ T, 0 < T →
      RawCovariationInMeasure P (vectorPath V) (fun ω => (B ω).restrict T) := by
  classical
  choose A ha ga using fun i => (hv i).variation h (hr i)
  have hrs (i j : ι) : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (V i + V j) t ω) := by
    filter_upwards [hr i,hr j] with ω hi hj using fun t => (hi t).add (hj t)
  choose R hd gd using fun i j => ((hv i).add (hv j) h.continuous).variation h (hrs i j)
  have hc : ∀ᵐ ω ∂P, IsCadlag (vectorPath V ω) :=
    (ae_all_iff.mpr fun i => (hv i).cadlag h (hr i)).mono fun _ hw => vectorPath_cadlag hw
  let Good := fun ω => MatrixClocks (vectorPath V ω) (fun i => A i ω) (fun i j => R i j ω)
  have hg : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [hc,ae_all_iff.mpr ha,ae_all_iff.mpr fun i =>
      ae_all_iff.mpr (hd i)] with ω hw hu hv using ⟨hw,hu,hv⟩
  let B := fun ω => if g : Good ω then g.bracket else default
  refine ⟨B,fun T hT => rawCovariation_of_polarization (A := A) (D := R) hT ?_ hc
    (fun i => ga i T hT) (fun i j => gd i j T hT) ?_⟩
  · intro t
    exact Measurable.of_eval fun i => ((hv i).adapted h.continuous h.adapted).measurable
  filter_upwards [hg] with ω hω
  rw [show B ω = hω.bracket by simp [B,hω]]
  exact hω.polarized T

end SimpleRule
end LevyIntegration.Noise
