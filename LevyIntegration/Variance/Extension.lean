module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

@[expose] public section

/-!
# Extension of an integral from a subspace

A continuous linear integral on elementary integrands extends to their norm
closure whenever the target space is complete. An exact norm identity on
elementary integrands passes to the extension by continuity.
-/

noncomputable section
namespace LevyIntegration

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Submodule ℝ E}

/-- Continuous extension of the integral to the norm closure of its domain. -/
def extendIntegral (f : S →L[ℝ] F) : S.topologicalClosure →L[ℝ] F :=
  f.extend (S.subtypeL.codRestrict S.topologicalClosure fun x => S.le_topologicalClosure x.property)

/-- On the original subspace the extended integral agrees with the given one. -/
@[simp] theorem extendIntegral_apply (f : S →L[ℝ] F) (x : S) :
    extendIntegral f ⟨x.val, S.le_topologicalClosure x.property⟩ = f x := by
  exact f.extend_eq
    (e := S.subtypeL.codRestrict S.topologicalClosure fun x => S.le_topologicalClosure x.property)
    ((denseRange_inclusion_iff (subset_closure (s := (S : Set E)))).2 Set.Subset.rfl)
    (isUniformEmbedding_set_inclusion (subset_closure (s := (S : Set E)))).isUniformInducing x

/-- The extended integral satisfies the same exact norm identity. -/
theorem norm_extendIntegral (f : S →L[ℝ] F) {c : ℝ} (h : ∀ x, ‖f x‖ = c * ‖x‖)
    (x : S.topologicalClosure) : ‖extendIntegral f x‖ = c * ‖x‖ := by
  have hd : DenseRange (fun y : S => (⟨y.val, S.le_topologicalClosure y.property⟩ :
      S.topologicalClosure)) :=
    (denseRange_inclusion_iff (subset_closure (s := (S : Set E)))).2 Set.Subset.rfl
  refine hd.induction_on x (isClosed_eq (extendIntegral f).continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro y
  rw [extendIntegral_apply]
  exact h y

end LevyIntegration
