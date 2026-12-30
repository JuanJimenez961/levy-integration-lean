module

public import LevyIntegration.Quadratic.Matrix
public import LevyIntegration.Quadratic.Polarization

@[expose] public section

/-! # Multivariate Itô formula for mixed Lévy integrals

All grid and summability assertions follow from the integral process hypotheses.
No a priori quadratic covariation convergence is required.
-/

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
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem IsProcess.cadlag (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  obtain ⟨Y,hy,_,hc,_⟩ := B.exists_cadlag_stopped hx.predictable hx.locally
  filter_upwards [hx.indistinguishable hy hr
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)] with ω hω
  simp only [hω]
  exact hc ω

variable [Fintype ι]

theorem polarizedClock (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) :
    ∀ᵐ ω ∂P, PolarizedClock (vectorPath V ω) (B.continuousBracket T F ω)
      (fun i => B.quadraticVariation (F i) ω) (fun i j => B.quadraticVariation (F i + F j) ω) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [total_polarization hv hT.le,jumpCross_interval hv hr hT i j] with ω hp hj
  intro a b ha hab hb
  rw [ContinuousBracket.interval _ _ _ ha hab hb,(hj a b ha hab hb).tsum_eq,
    hp i j b ⟨ha.trans hab,hb⟩,hp i j a ⟨ha,hab.trans hb⟩]
  ring

/-- The maximum discrepancy over all coordinate pairs and grid intervals
tends to zero in probability for the actual integral processes. -/
theorem rawCovariation (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) :
    RawCovariationInMeasure P (vectorPath V) (B.continuousBracket T F) := by
  refine rawCovariation_of_polarization hT (vectorPath_measurable hv) ?_
    (fun i => (hv i).gridVariation (hr i) hT) ?_ (polarizedClock hv hr hT)
  · filter_upwards [ae_all_iff.mpr fun i => (hv i).cadlag (hr i)] with ω hω
    exact vectorPath_cadlag hω
  intro i j
  refine ((hv i).add (hv j)).gridVariation ?_ hT
  filter_upwards [hr i,hr j] with ω hi hj
  exact fun t => (hi t).add (hj t)

/-- Jacod–Shiryaev change of variables on a fixed horizon, with the
first-order term characterized by convergence of its left endpoint sums. -/
theorem ito [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) :
    ∃ I : Ω → ℝ,
      TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop I ∧
      ∀ᵐ ω ∂P, HasSum (fun s : Ioc 0 T => f (vectorPath V ω s) -
        f (leftLim (vectorPath V ω) s) -
        fderiv ℝ f (leftLim (vectorPath V ω) s) (vectorPath V ω s - leftLim (vectorPath V ω) s))
        (f (vectorPath V ω T) - f (vectorPath V ω 0) - I ω -
          (B.continuousBracket T F ω).contract (vectorPath V ω) (hessian f) / 2) := by
  let _ := ξ.isProbability
  exact (rawCovariation hv hr hT).ito hf

end MixedBasis
end LevyIntegration.Noise
