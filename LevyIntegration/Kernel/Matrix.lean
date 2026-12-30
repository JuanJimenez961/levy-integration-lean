module

public import LevyIntegration.Kernel.Series
public import LevyIntegration.Quadratic.Matrix
public import LevyIntegration.Quadratic.Polarization

@[expose] public section

/-! # Raw matrix covariation with a predictable diffusion density -/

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
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

def continuousBracket (B : ξ.KernelModel) (T : ℝ) (F : ι → Field d Ω) :=
  GaussianWhite.continuousBracket T (fun i => B.σ * F i)

theorem continuousBracket_spec [Countable ι] (hv : ∀ i, B.IsProcess (F i) (V i)) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i j, (B.continuousBracket T F ω).density i j =
        density (B.σ * F i) (B.σ * F j) ω ∧
      ∀ t ∈ Icc 0 T, (B.continuousBracket T F ω).entry i j t =
        realPath (bracket (B.σ * F i) (B.σ * F j)) ω t :=
  GaussianWhite.continuousBracket_spec (fun i => B.diffusion_pred.mul (hv i).predictable)
    (fun i => (hv i).locally.energy (hv i).predictable) hT

theorem total_polarization [Countable ι] (hv : ∀ i, B.IsProcess (F i) (V i)) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ i j, ∀ t ∈ Icc 0 T,
      (B.quadraticVariation (F i + F j) ω t - B.quadraticVariation (F i) ω t -
        B.quadraticVariation (F j) ω t) / 2 =
        (B.continuousBracket T F ω).entry i j t + B.jumpCross (F i) (F j) ω t := by
  have he (i) := (hv i).locally.energy (hv i).predictable
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [continuousBracket_spec hv hT,
    bracket_polarization (B.diffusion_pred.mul (hv i).predictable) (B.diffusion_pred.mul (hv j).predictable)
      (he i) (he j) hT] with ω hd hh
  intro t ht
  simp only [quadraticVariation,Pi.add_apply,mul_add,jumpCross,(hd i j).2 t ht,hh t ht]
  ring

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
  refine rawCovariation_of_polarization hT (fun _ => Measurable.of_eval fun i => (hv i).adapted.measurable) ?_
    (fun i => (hv i).gridVariation (hr i) hT) ?_ (polarizedClock hv hr hT)
  · filter_upwards [ae_all_iff.mpr fun i => (hv i).cadlag (hr i)] with ω hω
    exact vectorPath_cadlag hω
  intro i j
  refine ((hv i).add (hv j)).gridVariation ?_ hT
  filter_upwards [hr i,hr j] with ω hi hj
  exact fun t => (hi t).add (hj t)

end KernelModel
end LevyIntegration.Noise
