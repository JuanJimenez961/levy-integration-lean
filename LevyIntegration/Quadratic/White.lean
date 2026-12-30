module

public import LevyIntegration.Quadratic.Integration
public import LevyIntegration.Gaussian.Version

@[expose] public section

/-! # Itô formula for white noise and for spatial convolution -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {D : Set (Space d)}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem IsProcess.continuous (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
  obtain ⟨Y,hy,_,_,hc⟩ := W.exists_continuous hx.predictable hx.finite
  filter_upwards [hx.indistinguishable hy hr
    (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt)] with ω hω
  simp only [hω]
  exact hc ω

variable [Fintype ι]

theorem vectorPath_continuous (hv : ∀ i, W.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∀ᵐ ω ∂P, Continuous (vectorPath V ω) := by
  filter_upwards [ae_all_iff.mpr fun i => (hv i).continuous (hr i)] with ω hc
  exact continuous_pi (fun i => (hc i).comp continuous_real_toNNReal)

theorem rawCovariation (hv : ∀ i, W.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) :
    RawCovariationInMeasure P (vectorPath V) (continuousBracket T F) := by
  have hc := vectorPath_continuous hv hr
  have hp (i) := (hv i).predictable
  have he (i) := (hv i).finite
  refine rawCovariation_of_polarization
    (A := fun i => realPath (bracket (F i) (F i)))
    (D := fun i j => realPath (bracket (F i + F j) (F i + F j))) hT
    (fun _ => Measurable.of_eval fun i => (hv i).adapted.measurable)
    (hc.mono fun _ hω => hω.isCadlag) (fun i => (hv i).gridVariation (hr i) hT) ?_ ?_
  · intro i j
    refine ((hv i).add (hv j)).gridVariation ?_ hT
    filter_upwards [hr i,hr j] with ω hi hj
    exact fun t => (hi t).add (hj t)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [hc,continuousBracket_spec hp he hT.le,
    bracket_polarization (hp i) (hp j) (he i) (he j) hT.le] with ω hω hd hb
  intro a b ha hab ht
  have hl (s : ℝ) : leftLim (vectorPath V ω) s = vectorPath V ω s :=
    leftLim_eq_of_tendsto (hω.continuousWithinAt.tendsto)
  have hu : a ∈ Icc 0 T := ⟨ha,hab.trans ht⟩
  have hv' : b ∈ Icc 0 T := ⟨ha.trans hab,ht⟩
  rw [ContinuousBracket.interval _ _ _ ha hab ht,(hd i j).2 b hv',(hd i j).2 a hu,
    hb a hu,hb b hv']
  simp [jumpValue,hl,incrementProduct]
  ring

/-- The jump remainder vanishes. The matrix density is the spatial inner
product, also when the fields have been obtained by spatial convolution. -/
theorem ito [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hv : ∀ i, W.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) :
    TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop
      (fun ω => f (vectorPath V ω T) - f (vectorPath V ω 0) -
        (continuousBracket T F ω).contract (vectorPath V ω) (hessian f) / 2) := by
  let _ := ξ.isProbability
  obtain ⟨I,hI,hJ⟩ := (rawCovariation hv hr hT).ito hf
  apply hI.congr (fun _ => EventuallyEq.rfl)
  filter_upwards [vectorPath_continuous hv hr,hJ] with ω hc hs
  have hl (s : ℝ) : leftLim (vectorPath V ω) s = vectorPath V ω s :=
    leftLim_eq_of_tendsto (hc.continuousWithinAt.tendsto)
  have he := hs.tsum_eq
  simp [hl] at he
  linarith

theorem colored_ito [DecidableEq ι] {κ : ι → Space d → ℝ} {f : (ι → ℝ) → ℝ}
    (hv : ∀ i, W.IsColoredProcess (κ i) (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) :
    TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop
      (fun ω => f (vectorPath V ω T) - f (vectorPath V ω 0) -
        (continuousBracket T (fun i => color (κ i) (F i)) ω).contract
          (vectorPath V ω) (hessian f) / 2) :=
  ito (fun i => (hv i).process) hr hT hf

end GaussianWhite
end LevyIntegration.Noise
