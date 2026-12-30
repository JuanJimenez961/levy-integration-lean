module

public import LevyIntegration.SpatialDaniell.Maximal
public import LevyIntegration.Process.UniformLimit

@[expose] public section

/-! # Uniform approximation of spatial processes by admissible simple fields -/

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

/-- All approximants are globally integrable even if the limit is
integrable only on finite horizons. The null set is independent of
the time horizon. -/
theorem Represents.uniform_approximation [SigmaFinite μ] (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) (hx : B.IsProcess (T.pull H) X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) :
    ∃ (S : ℕ → Integrand E Ω) (V : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ n, T.Test B (S n) ∧ B.IsProcess (T.pull (S n)) (V n) ∧
        ∀ ω, IsCadlag (fun s => V n s ω)) ∧
      (∀ n q, |S n q| ≤ |H q|) ∧ (∀ q, Tendsto (fun n => S n q) atTop (𝓝 (H q))) ∧
      (∀ t, Tendsto (fun n => T.mean B (beforeTime t (H - S n))) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        TendstoUniformlyOn (fun n s => V n s ω) (fun s => X s ω) atTop (Iic t) := by
  obtain ⟨S,hs,hb,he,ht⟩ := approximation h hp
  choose V hv _ _ hc _ using fun n =>
    (B.full_process_criterion (T.pull_predictable (hs n).1.1)).mpr (hs n).2.locally
  have hm (t : ℝ≥0) : Tendsto (fun n => T.mean B (beforeTime t (H - S n))) atTop (𝓝 0) := by
    apply (mean_iff_cap h fun n => beforeTime_predictable (hp.sub (hs n).1.1) t).mpr
    simp only [pull_beforeTime,pull_sub]
    refine (hx.locally t).cap_limit
      (fun n => (hx.predictable.sub (hv n).predictable).upTo t) ?_ ?_
    · intro n z
      have hu := T.pull_mono (G := H - S n) (H := H) (he n) z
      rw [pull_sub] at hu
      simp only [upTo,indicator]
      split
      · exact hu
      exact le_rfl
    intro z
    simp only [upTo,indicator]
    split
    · simpa using (tendsto_const_nhds (x := T.pull H z)).sub (T.pull_limit ht z)
    exact tendsto_const_nhds
  have ha (t : ℝ≥0) : B.Admissible (T.pull (beforeTime t H)) := by
    rw [pull_beforeTime]; exact hx.locally t
  have he' (n q) : |S n q - H q| ≤ |H q| := (abs_sub_comm _ _).le.trans (he n q)
  obtain ⟨k,hk,hu⟩ := exists_uniform_subseq_of_ucp (fun t _ hε =>
    ucp_of_dominated hx hr hv (fun n => ae_of_all _ fun ω => (hc n ω).isRightContinuous)
      t (ha t) he' ht hε)
  exact ⟨S ∘ k,V ∘ k,fun n => ⟨hs _,hv _,hc _⟩,fun n => hb _,
    fun q => (ht q).comp hk.tendsto_atTop,fun t => (hm t).comp hk.tendsto_atTop,hu⟩

end Transport
end Spatial
end LevyIntegration
