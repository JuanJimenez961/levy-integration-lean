module

public import LevyIntegration.SpatialDaniell.Linear

@[expose] public section

/-! # Linearity and stopping for the canonical spatial Lévy process -/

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

theorem IsIntegral.measurable (hi : T.IsIntegral C H I) :
    AEMeasurable I (driver.probabilityMeasure d) := hi.2.measurable

theorem IsIntegral.congr (hi : T.IsIntegral C H I) (h : I =ᵐ[driver.probabilityMeasure d] J) :
    T.IsIntegral C H J := ⟨hi.1,hi.2.congr h⟩

theorem IsIntegral.unique (hi : T.IsIntegral C H I) (hj : T.IsIntegral C H J) :
    I =ᵐ[driver.probabilityMeasure d] J := hi.2.unique hj.2

theorem IsIntegral.agree (hi : T.IsIntegral C H I) (hj : T.IsIntegral C G J) :
    ∀ᵐ ω ∂driver.probabilityMeasure d, (∀ y, H (y,ω) = G (y,ω)) → I ω = J ω := by
  filter_upwards [hi.2.agree hj.2] with ω hω
  intro h
  apply hω
  intro y
  simp only [pull_apply,h]

theorem IsIntegral.add (hi : T.IsIntegral C H I) (hj : T.IsIntegral C G J) :
    T.IsIntegral C (H+G) (I+J) :=
  ⟨hi.1.add hj.1,by rw [pull_add]; exact hi.2.add hj.2⟩

theorem IsIntegral.sub (hi : T.IsIntegral C H I) (hj : T.IsIntegral C G J) :
    T.IsIntegral C (H-G) (I-J) :=
  ⟨hi.1.sub hj.1,by rw [pull_sub]; exact hi.2.sub hj.2⟩

theorem IsIntegral.smul (hi : T.IsIntegral C H I) (c : ℝ) :
    T.IsIntegral C (c • H) (c • I) :=
  ⟨hi.1.const_smul c,by rw [pull_smul]; exact hi.2.smul c⟩

theorem IsIntegral.dominated (hi : T.IsIntegral C H I)
    (hg : Measurable[predictableSpace (noise d) E] G)
    (h : ∀ᵐ ω ∂driver.probabilityMeasure d, ∃ c : ℝ, ∀ y, |G (y,ω)| ≤ c * |H (y,ω)|) :
    ∃ J, T.IsIntegral C G J := by
  obtain ⟨J,hj⟩ := T.dominated hi.2 hg h
  exact ⟨J,hg,hj⟩

theorem IsIntegral.tendsto_of_dominated {F : ℕ → Integrand E (driver.Samples d)}
    {K : ℕ → driver.Samples d → ℝ} (hi : T.IsIntegral C H I) (hj : T.IsIntegral C G J)
    (hk : ∀ n, T.IsIntegral C (F n) (K n))
    (hb : ∀ n q, |H q - F n q| ≤ |G q|) (ht : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (H q))) :
    TendstoInMeasure (driver.probabilityMeasure d) K atTop I :=
  Transport.tendsto_of_dominated hi.2 hj.2 (fun n => (hk n).2) hb ht

theorem IsIntegral.countably_additive {A : ℕ → Set ((ℝ × E) × driver.Samples d)}
    {K : ℕ → driver.Samples d → ℝ} (hi : T.IsIntegral C ((⋃ j, A j).indicator H) I)
    (hk : ∀ n, T.IsIntegral C ((A n).indicator H) (K n)) (ha : Pairwise (Function.onFun Disjoint A)) :
    TendstoInMeasure (driver.probabilityMeasure d) (fun n => ∑ j ∈ Finset.range n, K j) atTop I :=
  Transport.countably_additive hi.2 (fun n => (hk n).2) ha

theorem IsProcess.value (hx : T.IsProcess C H X) (t : ℝ≥0) :
    T.IsIntegral C (beforeTime t H) (X t) :=
  ⟨beforeTime_predictable hx.1 t,by rw [pull_beforeTime]; exact hx.2.value t⟩

theorem IsProcess.add (hx : T.IsProcess C H X) (hy : T.IsProcess C G Y) :
    T.IsProcess C (H+G) (X+Y) :=
  ⟨hx.1.add hy.1,by rw [pull_add]; exact hx.2.add hy.2⟩

theorem IsProcess.adapted (hx : T.IsProcess C H X) : Adapted (noise d).F X :=
  hx.2.adapted

theorem IsProcess.cadlag (hx : T.IsProcess C H X)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂driver.probabilityMeasure d, IsCadlag (fun t => X t ω) := hx.2.cadlag hr

theorem IsProcess.indistinguishable (hx : T.IsProcess C H X) (hy : T.IsProcess C H Y)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂driver.probabilityMeasure d, ∀ t, X t ω = Y t ω :=
  hx.2.indistinguishable hy.2 hr hs

theorem IsProcess.stoppedValue (hx : T.IsProcess C H X)
    {τ : driver.Samples d → WithTop ℝ≥0} (hτ : IsStoppingTime (noise d).F τ)
    (hf : ∀ᵐ ω ∂driver.probabilityMeasure d, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂driver.probabilityMeasure d, IsRightContinuous (fun t => X t ω)) :
    T.IsIntegral C (stopped τ H) (MeasureTheory.stoppedValue X τ) :=
  ⟨stopped_predictable hx.1 hτ,by rw [pull_stopped]; exact hx.2.stoppedValue hτ hf hr⟩

end Transport
end Spatial
end LevyIntegration
