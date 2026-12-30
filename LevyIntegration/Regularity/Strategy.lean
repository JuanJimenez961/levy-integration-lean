module

public import LevyIntegration.Regularity.Bet
public import LevyIntegration.Regularity.Crossings

@[expose] public section

/-! # Predictable upcrossing strategies have tight gains -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Regularity MaximalInequality
variable {s t : ℝ≥0} {a b : ℝ}

private def position (E : Set Ω) (x : Ω → ℝ) (a b : ℝ) :=
  {ω | x ω ≤ a} ∪ (E ∩ {ω | x ω < b})

private theorem position_measurable {E : Set Ω} (ha : Adapted ξ.F X)
    (he : MeasurableSet[ξ.F s] E) (hst : s ≤ t) (a b : ℝ) :
    MeasurableSet[ξ.F t] (position E (X s) a b) :=
  ξ.F.mono hst _ ((measurableSet_le (ha s) measurable_const).union
    (he.inter (measurableSet_lt (ha s) measurable_const)))

private def credit (I : Ω → ℝ) (E : Set Ω) (x : Ω → ℝ) (c : ℝ) (ω : Ω) :=
  I ω + E.indicator (fun w => c - x w) ω

omit m in
private theorem credit_step (I : Ω → ℝ) (E : Set Ω) (x y : Ω → ℝ) (c : ℝ) (ω : Ω) :
    credit (I + E.indicator (y-x)) E y c ω = credit I E x c ω := by
  by_cases h : ω ∈ E <;> simp [credit,h]
  ring

omit m in
private theorem update {S : Finset ℝ≥0} {E : Set Ω} {ω : Ω}
    (hab : a < b) (hs : ∀ r ∈ S, r < s)
    (hu : Proceeds (fun r => X r ω) a b S (credit I E (X s) a ω) (credit I E (X s) b ω)) :
    let B := position E (X s) a b
    let J := I + B.indicator (X t-X s)
    Proceeds (fun r => X r ω) a b (insert s S) (credit J B (X t) a ω) (credit J B (X t) b ω) := by
  dsimp only
  rw [credit_step,credit_step]
  apply hu.insert hs
  all_goals
    by_cases he : ω ∈ E <;> by_cases ha : X s ω ≤ a <;> by_cases hb : X s ω < b <;>
      simp [credit,position,he,ha,hb] <;> linarith

private theorem strategy (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X) (hab : a < b) (S : Finset ℝ≥0)
    (ht : ∀ s ∈ S, s ≤ t) :
    ∃ G I E, D.Integral G I ∧ (∀ z, |G z| ≤ |upTo t H z|) ∧ MeasurableSet[ξ.F t] E ∧
      ∀ ω, Proceeds (fun r => X r ω) a b S (credit I E (X t) a ω) (credit I E (X t) b ω) := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    refine ⟨0,0,∅,⟨ξ.simpleField_zero.1,D.extension_zero⟩,fun _ => by simp,@MeasurableSet.empty Ω (ξ.F t),?_⟩
    intro ω
    simpa [credit] using Regularity.empty (fun r => X r ω) a b
  | insert s S hs ih =>
    have hst := ht s (Finset.mem_insert_self _ _)
    obtain ⟨G,I,E,hi,hb,he,hu⟩ := ih (t := s) (fun r hr => (hs r hr).le)
    let B := position E (X s) a b
    have hm : MeasurableSet[ξ.F s] B := position_measurable ha he le_rfl a b
    have hv := hx.trade hd hl hst hm
    exact ⟨_,_,B,⟨hi.1.add hv.1,hi.2.add hv.2 hd hi.1 hv.1⟩,
      trade_bound hst B hb,ξ.F.mono hst _ hm,fun ω => update hab hs (hu ω)⟩

theorem IsProcess.upcrossings (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X) (hab : a < b) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ f g : ℕ → ℝ≥0 → ℝ,
      (∀ n, Tracks (fun r => X r ω) a b (sampleTimes t n) (f n) (g n)) ∧
      ¬ Tendsto (fun n => f n t) atTop atTop := by
  choose G I E hi hb _ hu using fun n => strategy hx hd hl ha hab _ (sampleTimes_le t n)
  filter_upwards [(hx.value t).integrable.no_escape hd (hx.predictable.upTo t)
    (fun n => (hi n).1) (fun n => (hi n).2) hb] with ω hw
  choose f g h h' _ using fun n => hu n ω
  refine ⟨f,g,h,fun ht => hw (tendsto_atTop.mpr fun c => ?_)⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (c+|a-X t ω|))] with n hn
  have hb' := hn.trans (h' n t)
  by_cases he : ω ∈ E n <;> simp [credit,he] at hb' <;>
    linarith [le_abs_self (a-X t ω),abs_nonneg (a-X t ω),le_abs_self (I n ω)]

end SimpleRule
end LevyIntegration.Noise
