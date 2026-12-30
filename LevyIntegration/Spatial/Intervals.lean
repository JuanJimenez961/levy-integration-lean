module

public import LevyIntegration.Randomization.Splitting

@[expose] public section

/-! # Lebesgue volume on countably many disjoint unit intervals -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

/-- Closed intervals separated by unit gaps avoid any choice at endpoints. -/
def place (a : ℕ × unitInterval) : ℝ := 2 * (a.1:ℝ) + (a.2:ℝ)

theorem place_lt {a b : ℕ × unitInterval} (h : a.1 < b.1) : place a < place b := by
  have hn : (a.1:ℝ) + 1 ≤ b.1 := by exact_mod_cast h
  unfold place
  linarith [a.2.property.2,b.2.property.1]

theorem place_embedding : MeasurableEmbedding place := by
  have hm : Measurable place := by unfold place; fun_prop
  apply hm.measurableEmbedding
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have he : i = j := le_antisymm
    (le_of_not_gt fun hi => (place_lt (a := (j,v)) (b := (i,u)) hi).ne h.symm)
    (le_of_not_gt fun hi => (place_lt (a := (i,u)) (b := (j,v)) hi).ne h)
  subst j
  have hu : u = v := Subtype.ext (add_left_cancel h)
  rw [hu]

theorem block_volume (n : ℕ) (B : Set unitInterval) :
    volume ((fun u => place (n,u)) '' B) = volume B := by
  have e : (fun u => place (n,u)) '' B =
      (fun x => -(2*(n:ℝ)) + x) ⁻¹' (Subtype.val '' B) := by
    ext x
    change (∃ u ∈ B, 2*(n:ℝ) + (u:ℝ) = x) ↔ ∃ u ∈ B, (u:ℝ) = -(2*(n:ℝ)) + x
    exact exists_congr fun _ => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  rw [e,measure_preimage_add,unitInterval.volume_apply]

theorem intervals_apply (hs : MeasurableSet s) :
    volume (s ∩ range place) =
      ∑' n : ℕ, volume {u : unitInterval | place (n,u) ∈ s} := by
  let B := fun n : ℕ => s ∩ range (fun u : unitInterval => place (n,u))
  have e : s ∩ range place = ⋃ n, B n := by
    ext x
    simp [B,mem_range,Prod.exists,exists_and_left]
  have hd : Pairwise (onFun Disjoint B) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro x ⟨_,u,rfl⟩ ⟨_,v,h⟩
    exact hij (congrArg Prod.fst (place_embedding.injective h.symm))
  have hm (n : ℕ) : MeasurableEmbedding (fun u : unitInterval => place (n,u)) :=
    (place_embedding.measurable.comp (measurable_prodMk_left (x := n))).measurableEmbedding
      (fun _ _ he => congrArg Prod.snd (place_embedding.injective he))
  rw [e,measure_iUnion hd (fun n => hs.inter (hm n).measurableSet_range)]
  refine tsum_congr fun n => ?_
  rw [← block_volume n]
  exact congrArg volume image_preimage_eq_inter_range.symm

end Spatial
end LevyIntegration
