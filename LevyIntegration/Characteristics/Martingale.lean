module

public import LevyIntegration.Characteristics.Drift
public import LevyIntegration.Pair.Process

@[expose] public section

/-! # Common localization of continuous and purely discontinuous parts -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open ProbabilityTheory

theorem mass_stopAt_le_of_le {τ : Ω → WithTop ℝ≥0} {n : ℕ}
    (h : ∀ ω, τ ω ≤ ξ.characteristicTime H n ω) (ω : Ω) :
    ξ.mass (stopAt τ H) ω ≤ n := by
  refine le_trans ?_ (ξ.mass_stopAt_le H ω n)
  apply lintegral_mono
  intro y
  by_cases h' : 0 < y.1 ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · have h'' := h'.2.trans (h ω)
    simp only [stopAt,indicator,mem_ofPred_eq,ite_eq_left h',ite_eq_left (And.intro h'.1 h'')]
    exact le_rfl
  simp only [stopAt,indicator,mem_ofPred_eq,ite_eq_right h',characteristic_zero,zero_le]

/-- In the mixed model the residual after removing drift and uncompensated
large jumps includes the continuous Gaussian martingale. -/
def martingalePart (ξ : Noise d P) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :=
  ξ.smallPart H X

namespace GaussianWhite

variable {W : ξ.GaussianWhite}

theorem PairProcess.martingale_of_bounds (hx : W.PairProcess H G X) {n : ℕ}
    (hb : ∀ ω, ξ.mass H ω ≤ n) (he : fieldEnergy G P ≠ ∞) :
    Martingale (ξ.martingalePart H X) ξ.F P ∧ ∀ t, MemLp (ξ.martingalePart H X t) 2 P := by
  obtain ⟨J,Z,hj,hz,_,rfl⟩ := hx.components
  have h : ξ.martingalePart H (J+Z) = ξ.smallPart H J + Z := by
    funext t ω
    simp only [martingalePart,smallPart,Pi.add_apply]
    ring
  rw [h]
  have hu : LocallySquareIntegrable G P := fun _ => indicator_energy he
  exact ⟨(hj.small_martingale hx.jumpField hb).add (hz.martingale hu),fun t =>
    (hj.compensated_small hx.jumpField hb t).memLp_two.add (hz.integral hu t).memLp⟩

theorem PairProcess.martingalePart_zero (hx : W.PairProcess H G X) : ξ.martingalePart H X 0 =ᵐ[P] 0 := by
  filter_upwards [hx.initial] with ω hω
  simp [martingalePart,smallPart,upTo_initial,hω,largeDrift,drift,jump,χ,above]

/-- The truncated process minus the predictable drift is a locally
square-integrable martingale under the pathwise characteristic criterion. -/
theorem PairProcess.local_square (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun M => Martingale M ξ.F P ∧ ∀ t, MemLp (M t) 2 P)
      ξ.F (ξ.martingalePart H X) P := by
  let _ := ξ.complete
  obtain ⟨ha,hg⟩ := hx.finite
  have hl := (ha.characteristicTime hx.jumpField).min
    (energy_localizing hx.gaussianField hg)
  refine ⟨_,hl,fun n => ?_⟩
  let τ := fun ω => min (ξ.characteristicTime H n ω) (budgetTime (energyDensity G) n ω)
  have ht : IsStoppingTime ξ.F τ := hl.isStoppingTime n
  have he := stopAt_square (τ := τ) hx.gaussianField (n := n) (fun _ => min_le_right _ _)
  have hu := (hx.stopped ht hr).martingale_of_bounds (n := n)
    (mass_stopAt_le_of_le (fun _ => min_le_left _ _)) he
  unfold martingalePart at hu
  rw [smallPart_stopped] at hu
  let M := ξ.martingalePart H X
  have eq (t : ℝ≥0) : stoppedProcess M τ t =ᵐ[P]
      stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (M i)) τ t := by
    filter_upwards [hx.martingalePart_zero] with ω hω
    by_cases h : ⊥ < τ ω
    · simp only [stoppedProcess,indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]
    · have hz := not_bot_lt_iff.mp h
      simp only [stoppedProcess,indicator_of_notMem
        (show ω ∉ {ω | ⊥ < τ ω} from h),hz,min_eq_right bot_le]
      exact hω
  refine ⟨⟨?_,fun s t hst => ?_⟩,fun t => (hu.2 t).ae_eq (eq t)⟩
  · intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    exact Filtration.IsComplete.measurableSet_of_ae_eq
      ((hu.1.stronglyAdapted t).measurable hA) (μ := P) (EventuallyEq.preimage (eq t).symm A)
  · exact (condExp_congr_ae (eq t).symm).trans ((hu.1.condExp_ae_eq hst).trans (eq s))

end GaussianWhite

namespace MixedBasis

variable {B : ξ.MixedBasis}

theorem IsProcess.martingale_of_bounds (hx : B.IsProcess H X) {n : ℕ}
    (hb : ∀ ω, ξ.mass H ω ≤ n) (he : fieldEnergy (B.σ • H) P ≠ ∞) :
    Martingale (ξ.martingalePart H X) ξ.F P ∧ ∀ t, MemLp (ξ.martingalePart H X t) 2 P :=
  (B.pair_process_iff.mp hx).martingale_of_bounds hb he

theorem IsProcess.martingalePart_zero (hx : B.IsProcess H X) : ξ.martingalePart H X 0 =ᵐ[P] 0 :=
  (B.pair_process_iff.mp hx).martingalePart_zero

theorem IsProcess.local_square (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun M => Martingale M ξ.F P ∧ ∀ t, MemLp (M t) 2 P)
      ξ.F (ξ.martingalePart H X) P :=
  (B.pair_process_iff.mp hx).local_square hr

end MixedBasis
end LevyIntegration.Noise
