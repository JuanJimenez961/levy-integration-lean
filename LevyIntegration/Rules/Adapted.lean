module

public import LevyIntegration.Rules.Process
public import LevyIntegration.CellSimple

@[expose] public section

/-! # Adaptedness from values on simple fields -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

theorem SimpleField.restrict_time (hs : ξ.SimpleField H) (t : ℝ≥0) :
    ξ.SimpleField (upTo t H) :=
  hs.cell (D := {y : ST d | 0 < y.1 ∧ y.1 ≤ (t:ℝ)})
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

def AdaptedOnSimple (D : ξ.SimpleRule) : Prop :=
  ∀ S : Field d Ω, ξ.SimpleField S → ∀ (t : ℝ≥0) (I : Ω → ℝ),
    D.value (upTo t S) I → Measurable[ξ.F t] I

theorem Extension.adapted_at {t : ℝ≥0} (hi : D.Extension (upTo t H) I)
    (hd : D.OrderContinuousOnSimple) (ha : D.AdaptedOnSimple) (hp : ξ.Predictable H) :
    Measurable[ξ.F t] I := by
  let _ := ξ.complete
  obtain ⟨S,hs,_,he,ht⟩ := ξ.simple_dominated hp
  have hs' n := (hs n).restrict_time t
  choose K hk using fun n => D.exists_value _ (hs' n)
  have hm := hi.integrable.approximation hd (hp.upTo t) hs' (fun n z => by
    unfold upTo indicator
    split <;> [exact he n z; simp]) (fun z => by
      by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
      · simpa [upTo,indicator,h] using ht z
      simp [upTo,indicator,h])
  obtain ⟨k,_,hl⟩ := (hi.tendsto (hp.upTo t) hs' hk hm).exists_seq_tendsto_ae
  have hu : Measurable[ξ.F t] (fun ω => liminf (fun n => K (k n) ω) atTop) := by
    let : MeasurableSpace Ω := ξ.F t
    exact Measurable.liminf fun n => ha _ (hs (k n)) t _ (hk (k n))
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (hu hA) (μ := P)
  apply EventuallyEq.preimage
  filter_upwards [hl] with ω hω using hω.liminf_eq.symm

theorem IsProcess.adapted (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (ha : D.AdaptedOnSimple) : Adapted ξ.F X :=
  fun t => (hx.value t).adapted_at hd ha hx.predictable

end SimpleRule
end LevyIntegration.Noise
