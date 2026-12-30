module

public import LevyIntegration.Kernel.Sets
public import LevyIntegration.Rules.Maximal

@[expose] public section

/-! # Stopped processes and maximal bounds for predictable Lévy kernels -/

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

open MaximalInequality

theorem IsProcess.sub (hx : B.IsProcess H X) (hy : B.IsProcess G Y) :
    B.IsProcess (H-G) (X-Y) := by
  refine ⟨hx.predictable.sub hy.predictable,fun t => ?_⟩
  rw [upTo_sub]
  exact (hx.value t).sub (hy.value t)

theorem IsProcess.stopped (hx : B.IsProcess H X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ξ.F τ) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) :
    B.IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  rw [← B.normalized_process,← stopAt_div]
  exact (B.normalized_process.mpr hx).stopped B.normalized_regular.continuous
    B.normalized_regular.local_test hτ hr

theorem IsProcess.maximal (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (t : ℝ≥0) {ε : ℝ≥0∞} (he : 0 < ε) :
    P {ω | ε < runningSup X t ω} ≤ B.mean (upTo t H) / min 1 ε := by
  apply SimpleRule.maximal_of_stopped hx.adapted hr t he
  intro τ hτ
  have hi := (hx.stopped hτ hr).value t
  exact ⟨hi.measurable,hi.mean_bound (upTo_stopAt_le τ H t)⟩

variable {F : ℕ → Field d Ω} {V : ℕ → ℝ≥0 → Ω → ℝ}

theorem IsProcess.ucp (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (hv : ∀ n, B.IsProcess (F n) (V n))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous (fun s => V n s ω))
    (t : ℝ≥0) (hm : Tendsto (fun n => B.mean (upTo t (F n - H))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) := by
  apply (B.normalized_process.mpr hx).ucp_of_regular B.normalized_regular hr
    (fun n => B.normalized_process.mpr (hv n)) hc t _ he
  have heq n : F n / B.normalizer - H / B.normalizer = (F n - H) / B.normalizer :=
    funext fun _ => (sub_div _ _ _).symm
  simpa only [heq,upTo,← indicator_div,normalized_mean] using hm

theorem IsProcess.ucp_of_cap (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (hv : ∀ n, B.IsProcess (F n) (V n))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous (fun s => V n s ω))
    (t : ℝ≥0) (hm : Tendsto (fun n => B.cap (upTo t (F n - H))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) :=
  hx.ucp hr hv hc t ((B.mean_iff_cap fun n =>
    ((hv n).predictable.sub hx.predictable).upTo t).mpr hm) he

end KernelModel
end LevyIntegration.Noise
