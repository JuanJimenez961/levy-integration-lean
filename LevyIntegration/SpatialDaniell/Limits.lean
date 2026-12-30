module

public import LevyIntegration.SpatialDaniell.Uniform

@[expose] public section

/-! # Approximation and maximal bounds for the canonical spatial basis -/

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

open LocalTriplet

namespace Transport

variable {T : Transport d μ} {C : LocalTriplet (ℝ × E)}
    {H G : Integrand E (driver.Samples d)} {I J : driver.Samples d → ℝ}
    {X Y : ℝ≥0 → driver.Samples d → ℝ}

open MaximalInequality

theorem IsProcess.sub (hx : T.IsProcess C H X) (hy : T.IsProcess C G Y) :
    T.IsProcess C (H-G) (X-Y) :=
  ⟨hx.1.sub hy.1,by rw [pull_sub]; exact hx.2.sub hy.2⟩

theorem IsProcess.stopped (hx : T.IsProcess C H X)
    {τ : driver.Samples d → WithTop ℝ≥0} (hτ : IsStoppingTime (noise d).F τ)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun s => X s ω)) :
    T.IsProcess C (Spatial.stopped τ H) (stoppedProcess X τ) :=
  ⟨stopped_predictable hx.1 hτ,by rw [pull_stopped]; exact hx.2.stopped hτ hr⟩

variable [SigmaFinite μ]

theorem IsProcess.maximal (hx : T.IsProcess C H X)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun s => X s ω))
    (t : ℝ≥0) {ε : ℝ≥0∞} (he : 0 < ε) :
    driver.probabilityMeasure d {ω | ε < runningSup X t ω} ≤
      T.mean (T.model C) (beforeTime t H) / min 1 ε :=
  (T.represents_model C).maximal hx.1 hx.2 hr t he

theorem IsProcess.ucp {F : ℕ → Integrand E (driver.Samples d)}
    {V : ℕ → ℝ≥0 → driver.Samples d → ℝ} (hx : T.IsProcess C H X)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun s => X s ω))
    (hv : ∀ n, T.IsProcess C (F n) (V n))
    (hc : ∀ n, ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun s => V n s ω))
    (t : ℝ≥0)
    (hm : Tendsto (fun n => T.mean (T.model C) (beforeTime t (F n - H))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => driver.probabilityMeasure d
      {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) :=
  (T.represents_model C).ucp hx.1 hx.2 hr (fun n => (hv n).1) (fun n => (hv n).2) hc t hm he

theorem IsProcess.uniform_approximation (hx : T.IsProcess C H X)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun s => X s ω)) :
    ∃ (S : ℕ → Integrand E (driver.Samples d)) (V : ℕ → ℝ≥0 → driver.Samples d → ℝ),
      (∀ n, Simple μ (noise d) (S n) ∧ Admissible μ C (S n) ∧ T.IsProcess C (S n) (V n) ∧
        ∀ ω, IsCadlag (fun s => V n s ω)) ∧
      (∀ n q, |S n q| ≤ |H q|) ∧ (∀ q, Tendsto (fun n => S n q) atTop (𝓝 (H q))) ∧
      (∀ t, Tendsto (fun n => T.mean (T.model C) (beforeTime t (H - S n))) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂driver.probabilityMeasure d, ∀ t : ℝ≥0,
        TendstoUniformlyOn (fun n s => V n s ω) (fun s => X s ω) atTop (Iic t) := by
  obtain ⟨S,V,hs,hu⟩ := (T.represents_model C).uniform_approximation hx.1 hx.2 hr
  refine ⟨S,V,fun n => ?_,hu⟩
  obtain ⟨⟨hf,ha⟩,hv,hc⟩ := hs n
  exact ⟨hf,(T.admissible_iff C (predictableSpace_iff.mp hf.1).1).mp ha,⟨hf.1,hv⟩,hc⟩

end Transport
end Spatial
end LevyIntegration
