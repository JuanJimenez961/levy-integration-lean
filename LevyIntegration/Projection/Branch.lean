module

public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

/-! # Choosing a branch through a system of nonempty prefix cylinders -/

open Set Filter Function TopologicalSpace PiNat
open scoped Topology
noncomputable section
namespace LevyIntegration.Projection

abbrev Seq := ℕ → ℕ

theorem branch (p : Seq → ℕ → Prop) (h0 : p 0 0)
    (step : ∀ x n, p x n → ∃ z ∈ cylinder x n, p z (n+1))
    (respect : ∀ x z n, z ∈ cylinder x n → p x n → p z n) :
    ∃ f, ∀ n, p f n := by
  let move (n : ℕ) (w : {x // p x n}) : {x // p x (n+1)} :=
    ⟨_,(step w.val n w.property).choose_spec.2⟩
  let w : (n : ℕ) → {x // p x n} := Nat.rec ⟨0,h0⟩ move
  let f : Seq := fun n => (w (n+1)).val n
  have hw (n : ℕ) : (w (n+1)).val ∈ cylinder (w n).val n :=
    (step (w n).val n (w n).property).choose_spec.1
  have he (n : ℕ) : f ∈ cylinder (w n).val n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
      · rfl
      exact (ih i h).trans (hw n i h).symm
  exact ⟨f,fun n => respect _ _ n (he n) (w n).property⟩

theorem range_of_closure {α : Type*} [TopologicalSpace α] [T2Space α] {f : Seq → α}
    (hf : Continuous f) {y : α} {x : Seq} (h : ∀ n, y ∈ closure (f '' cylinder x n)) :
    y ∈ range f := by
  refine ⟨x,?_⟩
  by_contra hne
  obtain ⟨U,V,ho,hv,hx,hy,hd⟩ := t2_separation hne
  obtain ⟨_,⟨z,n,rfl⟩,hz,hs⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show x ∈ f ⁻¹' U from hx) (ho.preimage hf)
  rw [← mem_cylinder_iff_eq.mp hz] at hs
  obtain ⟨_,hw,w,hw',rfl⟩ := mem_closure_iff.mp (h n) V hv hy
  exact disjoint_left.mp hd (hs hw') hw

end LevyIntegration.Projection
