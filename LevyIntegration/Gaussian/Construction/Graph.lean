module

public import LevyIntegration.Gaussian.White
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-! # Extending a family with matching Gram matrices

The closed linear span of pairs is the graph of an isometry. Its
projection onto the first space is closed, even for a redundant family.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianConstruction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Set (E × F)}

def graph (S : Set (E × F)) := (Submodule.span ℝ S).topologicalClosure

theorem graph_mem {x : E × F} (hx : x ∈ S) : x ∈ graph S :=
  subset_closure (Submodule.subset_span hx : x ∈ Submodule.span ℝ S)

theorem graph_induction (Q : E × F → Prop) (hc : IsClosed {z | Q z})
    (hb : ∀ z ∈ S, Q z) (hz : Q 0) (ha : ∀ x y, Q x → Q y → Q (x+y))
    (hs : ∀ (r : ℝ) x, Q x → Q (r • x)) {z} (h : z ∈ graph S) : Q z := by
  suffices hsub : (Submodule.span ℝ S : Set (E × F)) ⊆ {z | Q z} from closure_minimal hsub hc h
  intro x hx
  exact Submodule.span_induction (p := fun x _ => Q x) hb hz
    (fun x y _ _ => ha x y) (fun r x _ => hs r x) hx

def Matches (S : Set (E × F)) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, inner ℝ z.2 w.2 = inner ℝ z.1 w.1

theorem Matches.norm (hm : Matches S) {z} (h : z ∈ graph S) : ‖z.2‖ = ‖z.1‖ := by
  have step (x : E × F) (hx : ∀ y ∈ S, inner ℝ x.2 y.2 = inner ℝ x.1 y.1) :
      ∀ y ∈ graph S, inner ℝ x.2 y.2 = inner ℝ x.1 y.1 := by
    intro y hy
    refine graph_induction (fun y => inner ℝ x.2 y.2 = inner ℝ x.1 y.1)
      (isClosed_eq (continuous_const.inner continuous_snd)
        (continuous_const.inner continuous_fst)) hx ?_ ?_ ?_ hy
    · simp
    · intro u v hu hv
      simp only [Prod.snd_add, Prod.fst_add, inner_add_right, hu,hv]
    · intro r u hu
      change inner ℝ x.2 (r • u.2) = inner ℝ x.1 (r • u.1)
      rw [inner_smul_right, inner_smul_right, hu]
  have hb : ∀ x ∈ S, inner ℝ z.2 x.2 = inner ℝ z.1 x.1 := by
    intro x hx
    rw [real_inner_comm,real_inner_comm x.1]
    exact step x (hm x hx) z h
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using
    congrArg Real.sqrt (step z hb z h)

theorem Matches.unique (hm : Matches S) {x : E} {y z : F}
    (hy : (x,y) ∈ graph S) (hz : (x,z) ∈ graph S) : y = z := by
  have h := hm.norm ((graph S).sub_mem hy hz)
  simpa [sub_eq_zero] using h

def domain (S : Set (E × F)) := (graph S).map (LinearMap.fst ℝ E F)

theorem Matches.closed [CompleteSpace E] [CompleteSpace F] (hm : Matches S) :
    IsClosed (domain S : Set E) := by
  let f := fun z : graph S => z.val.1
  have hi : _root_.Isometry f := by
    refine _root_.Isometry.of_dist_eq fun x y => ?_
    change dist x.val.1 y.val.1 = dist x.val y.val
    have h : ‖x.val.2 - y.val.2‖ = ‖x.val.1 - y.val.1‖ :=
      hm.norm ((graph S).sub_mem x.property y.property)
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,h,max_self]
  have he : (domain S : Set E) = range f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
  have hc : IsClosed (graph S : Set (E × F)) :=
    (Submodule.span ℝ S).isClosed_topologicalClosure
  let _ := hc.completeSpace_coe
  rw [he]
  exact hi.isClosedEmbedding.isClosed_range

theorem Matches.extend (hm : Matches S) (D : Submodule ℝ E) (hd : D ≤ domain S) :
    ∃ L : D →ₗᵢ[ℝ] F, ∀ x : D, (x.val,L x) ∈ graph S := by
  have h (x : D) : ∃ y, (x.val,y) ∈ graph S := by
    obtain ⟨z,hz,he⟩ := hd x.property
    rw [← he]
    exact ⟨z.2,hz⟩
  choose L hL using h
  let A : D →ₗ[ℝ] F := {
    toFun := L
    map_add' := fun x y => hm.unique (hL _) ((graph S).add_mem (hL x) (hL y))
    map_smul' := fun r x => hm.unique (hL _) ((graph S).smul_mem r (hL x)) }
  exact ⟨⟨A,fun x => hm.norm (hL x)⟩, hL⟩

end LevyIntegration.Noise.GaussianConstruction
