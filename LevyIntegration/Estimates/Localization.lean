module

public import LevyIntegration.Estimates.Martingale
public import LevyIntegration.Characteristics.Drift

@[expose] public section

/-! # Mixed local martingales with almost surely finite energy -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

open ProbabilityTheory

theorem admissible_of_energy (B : ξ.MixedBasis) (hw : ξ.White) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) : B.Admissible H := by
  apply (B.admissible_iff hp).mpr
  constructor
  · apply hw.admissible_of_path hp
    filter_upwards [he] with ω hω
    rw [jump_energy_path hp]
    exact ENNReal.mul_ne_top hw.finite hω
  filter_upwards [he] with ω hω
  exact (pathEnergy_ne_top_iff (hp.smul _) ω).mpr
    (((pathEnergy_ne_top_iff hp ω).mp hω).const_smul _)

theorem locally_of_energy (B : ξ.MixedBasis) (hw : ξ.White) (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) : B.LocallyAdmissible H :=
  fun t => B.admissible_of_energy hw (hp.upTo t) (he t)

theorem predictableBracket_predictable (B : ξ.MixedBasis)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    Measurable[ξ.F.predictable] (uncurry (B.predictableBracket H G)) :=
  measurable_const.mul (bracket_predictable hp hg)

theorem predictableBracket_stopped (B : ξ.MixedBasis) (H G : Field d Ω)
    (τ : Ω → WithTop ℝ≥0) :
    B.predictableBracket (stopAt τ H) (stopAt τ G) =
      stoppedProcess (B.predictableBracket H G) τ := by
  funext t ω
  rw [predictableBracket,bracket_stopped]
  rfl

theorem IsProcess.indicator_stopped (hx : B.IsProcess H X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    B.IsProcess (stopAt τ H)
      (stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (X i)) τ) := by
  refine (hx.stopped hτ hr).congr fun t => ?_
  filter_upwards [hx.zero] with ω hω
  by_cases h : ⊥ < τ ω
  · simp only [stoppedProcess,indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]
  have he : τ ω = ⊥ := not_bot_lt_iff.mp h
  simp only [stoppedProcess,indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from h),
    he,min_eq_right bot_le]
  exact hω

/-- Energy localization makes every stopped process a true martingale with
square-integrable values, without any global expected-energy assumption. -/
theorem IsProcess.locally_square_martingale (hx : B.IsProcess H X)
    (hw : ξ.White) (hf : LocallyFiniteEnergy H P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun Y => Martingale Y ξ.F P ∧ ∀ t, MemLp (Y t) 2 P) ξ.F X P := by
  refine ⟨_,energy_localizing hx.predictable hf,fun n => ?_⟩
  have hy := hx.indicator_stopped (budgetTime_stopping (energy_adapted hx.predictable) n) hr
  have he : LocallySquareIntegrable (stopAt (budgetTime (energyDensity H) n) H) P :=
    locallySquare_of_energy (stopAt_square hx.predictable (n := n) fun _ => le_rfl)
  exact ⟨hy.martingale hw he,hy.memLp hw he⟩

/-- The integrated product compensates the product after common localization. -/
theorem IsProcess.product_local_martingale (hx : B.IsProcess H X) (hy : B.IsProcess G Y)
    (hw : ξ.White) (he : LocallyFiniteEnergy H P) (hf : LocallyFiniteEnergy G P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    Locally (fun Z => Martingale Z ξ.F P) ξ.F
      (fun t ω => X t ω * Y t ω - B.predictableBracket H G t ω) P := by
  have hl := (energy_localizing hx.predictable he).min
    (energy_localizing hy.predictable hf)
  refine ⟨_,hl,fun n => ?_⟩
  let τ : Ω → WithTop ℝ≥0 :=
    fun ω => min (budgetTime (energyDensity H) n ω) (budgetTime (energyDensity G) n ω)
  have ht : IsStoppingTime ξ.F τ := hl.isStoppingTime n
  have hu : LocallySquareIntegrable (stopAt τ H) P :=
    locallySquare_of_energy (stopAt_square hx.predictable (n := n) fun _ => min_le_left _ _)
  have hv : LocallySquareIntegrable (stopAt τ G) P :=
    locallySquare_of_energy (stopAt_square hy.predictable (n := n) fun _ => min_le_right _ _)
  have hm := (hx.indicator_stopped ht hr).product_martingale (hy.indicator_stopped ht hs) hw hu hv
  rw [predictableBracket_stopped] at hm
  convert hm using 1
  funext t ω
  change stoppedProcess (fun i => {x | ⊥ < τ x}.indicator
    (fun x => X i x * Y i x - B.predictableBracket H G i x)) τ t ω = _
  by_cases h : ⊥ < τ ω
  · simp only [stoppedProcess,indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]
  have hz : τ ω = ⊥ := not_bot_lt_iff.mp h
  simp only [stoppedProcess,indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from h),
    hz,min_eq_right bot_le,show (⊥ : WithTop ℝ≥0).untopA = 0 from rfl,
    predictableBracket,bracket_zero,mul_zero,sub_zero]

theorem local_martingale_of_energy (B : ξ.MixedBasis) (hw : ξ.White) (hp : ξ.Predictable H)
    (he : LocallyFiniteEnergy H P) :
    ∃ X, B.IsProcess H X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y ξ.F P ∧ ∀ t, MemLp (Y t) 2 P) ξ.F X P := by
  obtain ⟨X,hx,_,hc,_⟩ := B.exists_cadlag_stopped hp (B.locally_of_energy hw hp he)
  exact ⟨X,hx,hc,hx.locally_square_martingale hw he
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)⟩

end MixedBasis
end LevyIntegration.Noise
