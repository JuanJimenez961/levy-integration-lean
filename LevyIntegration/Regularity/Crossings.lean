module

public import LevyIntegration.Estimates.Supremum

@[expose] public section

/-! # Finite upcrossing bounds

Two increasing functions record the guaranteed proceeds of the trading
strategy, valuing a position at the lower and upper thresholds respectively.
Each completed crossing increases the lower bound by at least b − a.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Regularity

variable {x f g : ℝ≥0 → ℝ} {a b u v : ℝ} {s t : ℝ≥0} {S : Finset ℝ≥0}

structure Tracks (x : ℝ≥0 → ℝ) (a b : ℝ) (S : Finset ℝ≥0) (f g : ℝ≥0 → ℝ) : Prop where
  lower : Monotone f
  upper : Monotone g
  nonneg : ∀ r, 0 ≤ f r
  buy : ∀ r ∈ S, x r ≤ a → f r + (b-a) ≤ g r
  sell : ∀ r ∈ S, b ≤ x r → g r ≤ f r

def Proceeds (x : ℝ≥0 → ℝ) (a b : ℝ) (S : Finset ℝ≥0) (u v : ℝ) : Prop :=
  ∃ f g, Tracks x a b S f g ∧ (∀ r, f r ≤ u) ∧ ∀ r, g r ≤ v

theorem empty (x : ℝ≥0 → ℝ) (a b : ℝ) : Proceeds x a b ∅ 0 0 :=
  ⟨0,0,⟨monotone_const,monotone_const,fun _ => le_rfl,by simp,by simp⟩,
    fun _ => le_rfl,fun _ => le_rfl⟩

private def extendAt (f : ℝ≥0 → ℝ) (s : ℝ≥0) (u : ℝ) (r : ℝ≥0) :=
  if s ≤ r then u else f r

private theorem extendAt_spec (hm : Monotone f) (hu : ∀ r, f r ≤ u) (s : ℝ≥0) :
    Monotone (extendAt f s u) ∧ ∀ r, extendAt f s u r ≤ u := by
  unfold extendAt
  constructor
  · intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact hm hij | exact hu _ | grind
  · intro r
    split <;> [exact le_rfl; exact hu _]

theorem Proceeds.insert (h : Proceeds x a b S u v) (hs : ∀ r ∈ S, r < s)
    {u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') (hl : x s ≤ a → u'+(b-a) ≤ v')
    (hh : b ≤ x s → v' ≤ u') :
    Proceeds x a b (insert s S) u' v' := by
  obtain ⟨f,g,hc,hf,hg⟩ := h
  obtain ⟨hp,hp'⟩ := extendAt_spec hc.lower (fun r => (hf r).trans hu) s
  obtain ⟨hq,hq'⟩ := extendAt_spec hc.upper (fun r => (hg r).trans hv) s
  refine ⟨_,_,⟨hp,hq,?_,?_,?_⟩,hp',hq'⟩
  · intro r
    exact le_trans (hc.nonneg r) (by unfold extendAt; split <;> [exact (hf r).trans hu; exact le_rfl])
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl|h
    · simpa only [extendAt,le_refl,ite_true] using hl
    simpa only [extendAt,not_le.mpr (hs r h),ite_false] using hc.buy r h
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl|h
    · simpa only [extendAt,le_refl,ite_true] using hh
    simpa only [extendAt,not_le.mpr (hs r h),ite_false] using hc.sell r h

theorem Tracks.cross (h : Tracks x a b S f g) (hs : s ∈ S) (ht : t ∈ S)
    (hst : s ≤ t) (hl : x s ≤ a) (hh : b ≤ x t) : f s + (b-a) ≤ f t :=
  (h.buy s hs hl).trans ((h.upper hst).trans (h.sell t ht hh))

end LevyIntegration.Regularity
