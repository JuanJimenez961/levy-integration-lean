module

public import LevyIntegration.Quadratic.Combined
public import LevyIntegration.Mixed.Maximal

@[expose] public section

/-! # Quadratic variation of a scalar mixed integral -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

/-- The two terms are the integral of the Gaussian variance density and
the sum of the squares of the actual transformed marks. -/
def quadraticVariation (B : ξ.MixedBasis) (H : Field d Ω) :=
  realPath (bracket (B.σ • H) (B.σ • H)) + realPath (ξ.jumpSquare H)

theorem IsProcess.gridVariation (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hT : 0 < T) :
    GridVariation P T (realPath X) (B.quadraticVariation H) := by
  obtain ⟨J,Z,hj,hz,hc,rfl⟩ := hx.components
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => J t ω) := by
    filter_upwards [hr] with ω hω
    intro t
    have he : (fun s => (J + Z) s ω) - (fun s => Z s ω) = fun s => J s ω := by
      funext s
      simp
    rw [← he]
    exact (hω t).sub (hc ω).continuousWithinAt
  have hg := hz.gridVariation (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt) hT
  rw [add_comm J Z]
  exact hj.gridVariation_add hx.predictable hrc hT hg (ae_of_all _ hc)
    (fun _ => hz.adapted.measurable.aemeasurable)
    (fun _ => (bracket_adapted hz.predictable hz.predictable).measurable.aemeasurable)

end MixedBasis
end LevyIntegration.Noise
