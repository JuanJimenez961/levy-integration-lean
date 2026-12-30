module

public import LevyIntegration.Marked.Stopping
public import LevyIntegration.Process.MarkedMartingale
public import LevyIntegration.Process.Clock
public import LevyIntegration.Variance.Mean

@[expose] public section

/-! # Local square martingales for finite pathwise mark energy -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
variable {τ : Ω → WithTop ℝ≥0}
open ProbabilityTheory

theorem IsLocalMarkedIntegral.compensated (hx : ξ.IsLocalMarkedIntegral R X)
    (hf : (∫⁻ ω, ξ.markMass markSquare R ω ∂P) ≠ ∞) (t : ℝ≥0) :
    ξ.CompensatedL2 (markUpTo t R) (X t) := by
  have hp := hx.1.markUpTo t
  have hu := markUpTo_second t hf
  obtain ⟨I,hi⟩ := exists_compensated hp hu
  exact hi.congr_right ((hi.localCompensated hp hu).unique (hx.value t))

theorem IsLocalMarkedIntegral.square_martingale (hx : ξ.IsLocalMarkedIntegral R X)
    (hf : (∫⁻ ω, ξ.markMass markSquare R ω ∂P) ≠ ∞) :
    Martingale X ξ.F P ∧ ∀ t, MemLp (X t) 2 P :=
  ⟨hx.1.marked_martingale hf (hx.compensated hf) hx.2.1,fun t => (hx.compensated hf t).memLp_two⟩

def markTimeBudget (ξ : Noise d P) (R : MarkField d Ω) :=
  budgetTime (ξ.markDensity markSquare R)

theorem IsLocalMarkedIntegral.localizing (hx : ξ.IsLocalMarkedIntegral R X) :
    IsLocalizingSequence ξ.F (ξ.markTimeBudget R) P := by
  apply budgetTime_localizing (hx.1.mark_clock markSquare_meas markSquare_zero)
  intro t
  simp only [hx.1.past_markDensity markSquare_meas markSquare_zero]
  exact hx.energy t

theorem RealPredictable.stop_square (hr : ξ.RealPredictable R)
    (h : ∀ ω, τ ω ≤ ξ.markTimeBudget R n ω) :
    (∫⁻ ω, ξ.markMass markSquare (Noise.markStop τ R) ω ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top (hr.markClip_finite markSquare_meas markSquare_zero n)
    (lintegral_mono fun ω => lintegral_mono fun a => ?_)
  unfold Noise.markStop
  rw [indicator_apply]
  split
  · next ha =>
    have he := (le_budgetTime _ _ _ _).mp (ha.2.trans (h ω))
    rw [Real.coe_toNNReal _ ha.1.le] at he
    have hc : ξ.markClip markSquare R n ω a = R ω a :=
      indicator_of_mem (show a ∈ {u : Mark d | (u.1,ω) ∈ ξ.markRegion markSquare R n} from he) _
    rw [hc]
  simp

theorem IsLocalMarkedIntegral.locally_square_martingale (hx : ξ.IsLocalMarkedIntegral R X) :
    Locally (fun Y => Martingale Y ξ.F P ∧ ∀ t, MemLp (Y t) 2 P) ξ.F X P :=
  ⟨_,hx.localizing,fun n =>
    (hx.indicator_stopped (hx.localizing.isStoppingTime n)).square_martingale
      (hx.1.stop_square (n := n) fun _ => le_rfl)⟩

end LevyIntegration.Noise
