module

public import LevyIntegration.SpatialDaniell.Laws
public import LevyIntegration.Kernel.Maximal

@[expose] public section

/-! # Maximal estimate and uniform convergence in the intrinsic spatial mean -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

open MaximalInequality

theorem Represents.maximal [SigmaFinite μ] (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hx : B.IsProcess (T.pull H) X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (t : ℝ≥0) {ε : ℝ≥0∞} (he : 0 < ε) :
    P {ω | ε < runningSup X t ω} ≤ T.mean B (beforeTime t H) / min 1 ε := by
  apply SimpleRule.maximal_of_stopped hx.adapted hr t he
  intro τ hτ
  have hi := (hx.stopped hτ hr).value t
  refine ⟨hi.measurable,mean_bound h (beforeTime_predictable (stopped_predictable hp hτ) t)
    ?_ (fun q => ?_)⟩
  · rw [T.pull_beforeTime,T.pull_stopped]
    exact hi
  · simp only [beforeTime,stopped,indicator]
    split_ifs <;> simp

variable {F : ℕ → Integrand E Ω} {V : ℕ → ℝ≥0 → Ω → ℝ}

theorem Represents.ucp [SigmaFinite μ] (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hx : B.IsProcess (T.pull H) X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (hf : ∀ n, Measurable[predictableSpace ξ E] (F n))
    (hv : ∀ n, B.IsProcess (T.pull (F n)) (V n))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous (fun s => V n s ω))
    (t : ℝ≥0) (hm : Tendsto (fun n => T.mean B (beforeTime t (F n - H))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) := by
  apply hx.ucp_of_cap hr hv hc t _ he
  simpa only [pull_beforeTime,pull_sub] using
    (mean_iff_cap h fun n => beforeTime_predictable ((hf n).sub hp) t).mp hm

/-- Only the restriction of the common dominating field to the time
interval needs to be admissible. This works for general transports. -/
theorem ucp_of_dominated (hx : B.IsProcess (T.pull H) X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω))
    (hv : ∀ n, B.IsProcess (T.pull (F n)) (V n))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous (fun s => V n s ω))
    (t : ℝ≥0) (ha : B.Admissible (T.pull (beforeTime t G)))
    (hb : ∀ n q, |F n q - H q| ≤ |G q|) (ht : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (H q)))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) := by
  apply hx.ucp_of_cap hr hv hc t _ he
  rw [pull_beforeTime] at ha
  refine ha.cap_limit (fun n => ((hv n).predictable.sub hx.predictable).upTo t) ?_ ?_
  · intro n z
    have hh := T.pull_mono (G := F n - H) (H := G) (hb n) z
    rw [pull_sub] at hh
    simp only [upTo,indicator]
    split
    · exact hh
    exact le_rfl
  intro z
  simp only [upTo,indicator]
  split
  · simpa using (T.pull_limit ht z).sub (tendsto_const_nhds (x := T.pull H z))
  exact tendsto_const_nhds

end Transport
end Spatial
end LevyIntegration
