module

public import LevyIntegration.Gaussian.Martingale
public import LevyIntegration.Process.Clock
import all LevyIntegration.Gaussian.LocalClock
import all LevyIntegration.Variance.Bracket

@[expose] public section

/-! # Gaussian localization by the energy clock -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}
variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open ProbabilityTheory

omit m in
theorem past_energy (H : Field d Ω) (t : ℝ≥0) (ω : Ω) :
    LevyIntegration.past (energyDensity H) t ω = pathEnergy (upTo t H) ω := by
  unfold pathEnergy
  rw [density_eq,squareWeight_past,density_eq]
  rfl

theorem energy_adapted (hp : ξ.Predictable H) (t : ℝ≥0) :
    Measurable[ξ.F t] (LevyIntegration.past (energyDensity H) t) := by
  rw [density_eq]
  exact squareWeight_meas hp t

theorem energy_localizing (hp : ξ.Predictable H) (he : LocallyFiniteEnergy H P) :
    IsLocalizingSequence ξ.F (budgetTime (energyDensity H)) P := by
  apply budgetTime_localizing (energy_adapted hp)
  intro t
  simp only [past_energy]
  exact he t

theorem stopAt_square (hp : ξ.Predictable H) {n : ℕ}
    (h : ∀ ω, τ ω ≤ budgetTime (energyDensity H) n ω) :
    fieldEnergy (stopAt τ H) P ≠ ∞ := by
  refine ne_top_of_le_ne_top (stopped_square hp n) (lintegral_mono fun ω =>
    pathEnergy_mono (fun z => ?_) ω)
  unfold stopAt
  rw [indicator_apply]
  split
  · next hz =>
    have he := (le_budgetTime _ _ _ _).mp (hz.2.trans (h _))
    rw [Real.coe_toNNReal _ hz.1.le] at he
    rw [indicator_of_mem (show z ∈ stopRegion H n from he)]
  simp

theorem IsProcess.indicator_stopped (hx : W.IsProcess H X) (hτ : IsStoppingTime ξ.F τ)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.IsProcess (stopAt τ H)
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
theorem IsProcess.locally_square_martingale (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun Y => Martingale Y ξ.F P ∧ ∀ t, MemLp (Y t) 2 P) ξ.F X P := by
  refine ⟨_,energy_localizing hx.predictable hx.finite,fun n => ?_⟩
  have hy := hx.indicator_stopped (budgetTime_stopping (energy_adapted hx.predictable) n) hr
  have he : LocallySquareIntegrable (stopAt (budgetTime (energyDensity H) n) H) P :=
    fun _ => indicator_energy (stopAt_square hx.predictable (n := n) fun _ => le_rfl)
  exact ⟨hy.martingale he,fun t => (hy.integral he t).memLp⟩

theorem IsProcess.local_martingale (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun Y => Martingale Y ξ.F P) ξ.F X P :=
  (hx.locally_square_martingale hr).left

omit m in
theorem bracket_stopped (H G : Field d Ω) (τ : Ω → WithTop ℝ≥0) :
    bracket (stopAt τ H) (stopAt τ G) = stoppedProcess (bracket H G) τ := by
  funext t ω
  simp only [bracket,upTo_stopAt,stoppedProcess]

omit m in
theorem bracket_zero (H G : Field d Ω) (ω : Ω) : bracket H G 0 ω = 0 := by
  simp [bracket,upTo,indicator,show ∀ x : ℝ, ¬(0 < x ∧ x ≤ 0) from
    fun _ h => not_lt_of_ge h.2 h.1]

/-- The integrated product compensates the product after common localization. -/
theorem IsProcess.product_local_martingale (hx : W.IsProcess H X) (hy : W.IsProcess G Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    Locally (fun Z => Martingale Z ξ.F P) ξ.F
      (fun t ω => X t ω * Y t ω - bracket H G t ω) P := by
  have hl := (energy_localizing hx.predictable hx.finite).min
    (energy_localizing hy.predictable hy.finite)
  refine ⟨_,hl,fun n => ?_⟩
  let τ : Ω → WithTop ℝ≥0 :=
    fun ω => min (budgetTime (energyDensity H) n ω) (budgetTime (energyDensity G) n ω)
  have ht : IsStoppingTime ξ.F τ := hl.isStoppingTime n
  have hu : LocallySquareIntegrable (stopAt τ H) P :=
    fun _ => indicator_energy (stopAt_square hx.predictable (n := n) fun _ => min_le_left _ _)
  have hv : LocallySquareIntegrable (stopAt τ G) P :=
    fun _ => indicator_energy (stopAt_square hy.predictable (n := n) fun _ => min_le_right _ _)
  have hm := (hx.indicator_stopped ht hr).product_martingale (hy.indicator_stopped ht hs) hu hv
  rw [bracket_stopped] at hm
  convert hm using 1
  funext t ω
  change stoppedProcess (fun i => {x | ⊥ < τ x}.indicator
    (fun x => X i x * Y i x - bracket H G i x)) τ t ω = _
  by_cases h : ⊥ < τ ω
  · simp only [stoppedProcess,indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]
  have hz : τ ω = ⊥ := not_bot_lt_iff.mp h
  simp only [stoppedProcess,indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from h),
    hz,min_eq_right bot_le,zero_mul,show (⊥ : WithTop ℝ≥0).untopA = 0 from rfl,
    bracket_zero,sub_zero]

end LevyIntegration.Noise.GaussianWhite
