module

public import LevyIntegration.Regularity.Right
public import LevyIntegration.Rules.Adapted

@[expose] public section

/-! # Regularization of an arbitrary time-indexed Daniell integral

The hypotheses refer to simple tests. Path regularity is a conclusion.
Only the filtration and probability space of the noise are used.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Regularity

/-- The three properties on simple tests used for path regularization. -/
structure Regular (D : ξ.SimpleRule) : Prop where
  continuous : D.OrderContinuousOnSimple
  local_test : D.Local
  adapted : D.AdaptedOnSimple

theorem IsProcess.regularize (hx : D.IsProcess H X) (h : D.Regular) :
    ∃ Y, D.IsProcess H Y ∧ Adapted ξ.F Y ∧ (∀ ω, Y 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => Y t ω)) ∧ ∀ t, X t =ᵐ[P] Y t := by
  have ha := hx.adapted h.continuous h.adapted
  let Z t ω := version (fun r => X r ω) t
  let A := {ω | (∀ n : ℕ, Controlled (fun r => X r ω) n) ∧ Z 0 ω = 0}
  let Y := fun t => A.indicator (Z t)
  have he t : X t =ᵐ[P] Z t := hx.version_eq h.continuous h.local_test ha t
  have hu : ∀ᵐ ω ∂P, ω ∈ A :=
    (hx.controlled h.continuous h.local_test ha).and ((he 0).symm.trans hx.initial)
  have hv t : X t =ᵐ[P] Y t := (he t).trans (hu.mono fun _ hω => (indicator_of_mem hω _).symm)
  have hy : D.IsProcess H Y := ⟨hx.predictable,fun t => (hx.value t).congr (hv t)⟩
  refine ⟨Y,hy,hy.adapted h.continuous h.adapted,fun ω => ?_,fun ω => ?_,hv⟩
  · by_cases hω : ω ∈ A
    · exact (indicator_of_mem hω _).trans hω.2
    exact indicator_of_notMem hω _
  by_cases hω : ω ∈ A
  · simp only [Y,indicator_of_mem hω]
    exact version_cadlag hω.1
  simp only [Y,indicator_of_notMem hω]
  exact IsCadlag.const

theorem IsProcess.cadlag (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  obtain ⟨Y,hy,_,_,hc,_⟩ := hx.regularize h
  filter_upwards [hx.indistinguishable hy hr (ae_of_all _ fun ω => (hc ω).isRightContinuous)]
    with ω hω
  simpa only [hω] using (show IsCadlag (fun t => Y t ω) from hc ω)

def LocallyIntegrable (D : ξ.SimpleRule) (H : Field d Ω) : Prop :=
  ∀ t, D.DaniellIntegrable (upTo t H)

/-- No version, convergence of partitions, or model of the integrator
is required as input. The stopping identity includes the value at the stop. -/
theorem process_criterion (h : D.Regular) (hp : ξ.Predictable H) :
    (∃ X, D.IsProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime ξ.F τ → D.IsProcess (stopAt τ H) (stoppedProcess X τ)) ↔
    D.LocallyIntegrable H := by
  refine ⟨fun ⟨_,hx,_⟩ t => (hx.value t).integrable,fun hi => ?_⟩
  choose Y hy using fun t => (hi t).exists_extension (hp.upTo t)
  obtain ⟨X,hx,ha,h0,hc,_⟩ := (show D.IsProcess H Y from ⟨hp,hy⟩).regularize h
  exact ⟨X,hx,ha,h0,hc,fun _ hτ => hx.stopped h.continuous h.local_test hτ
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)⟩

theorem IsProcess.ucp_of_regular (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hv : ∀ n, D.IsProcess (F n) (V n))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V n t ω))
    (t : ℝ≥0) (hm : Tendsto (fun n => D.mean (upTo t (F n-H))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0) :=
  hx.ucp h.continuous h.local_test (hx.adapted h.continuous h.adapted) hr hv
    (fun n => (hv n).adapted h.continuous h.adapted) hc t hm he

end SimpleRule
end LevyIntegration.Noise
