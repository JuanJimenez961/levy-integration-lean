module

public import LevyIntegration.Quadratic.FiniteVariation

@[expose] public section

/-! # From scalar variation at grid nodes to matrix variation on all grid intervals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {ι : Type*} [Fintype ι] {X : ℝ → ι → ℝ} {C : ContinuousBracket ι T}
    {A : ι → ℝ → ℝ} {D : ι → ι → ℝ → ℝ}

omit [Fintype ι] in
theorem ContinuousBracket.interval (C : ContinuousBracket ι T) (i j : ι)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in Ioc a b, C.density i j s ∂C.clock) = C.entry i j b - C.entry i j a := by
  have hd : Disjoint (Ioc 0 a) (Ioc a b) := disjoint_left.mpr fun _ h k => h.2.not_gt k.1
  have hi := (C.integrable i j).mono_set Ioc_subset_Icc_self
  rw [ContinuousBracket.entry,ContinuousBracket.entry,← Ioc_union_Ioc_eq_Ioc ha hab,
    setIntegral_union hd measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc le_rfl (hab.trans hb)))
      (hi.mono_set (Ioc_subset_Ioc ha hb)),add_sub_cancel_left]

omit [Fintype ι] in
theorem taggedSum_crossSum (hT : 0 < T) (X : ℝ → ι → ℝ) (i j : ι)
    {n u v : ℕ} (hu : u ≤ v) (hv : v ≤ n+1) :
    taggedSum T (cellValue T X (incrementProduct i j))
      ((Ico (itoNode T n u) (itoNode T n v)).indicator (fun _ => 1)) n =
    crossSum T (fun s => X s i) (fun s => X s j) n v -
      crossSum T (fun s => X s i) (fun s => X s j) n u := by
  have he : Finset.Ico u v = (Finset.range (n+1)).filter (fun k => u ≤ k ∧ k < v) := by
    ext k
    simp only [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range]
    omega
  rw [taggedSum,crossSum,crossSum,← Finset.sum_Ico_eq_sub _ hu,he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp only [indicator,mem_Ico,(itoNode_mono hT n).le_iff_le,(itoNode_mono hT n).lt_iff_lt]
  split
  · rw [one_mul]
    rfl
  · rw [zero_mul]

/-- Polarization separates the continuous matrix from actual jump products.
Here A is the diagonal and D gives the variation of pairwise sums. -/
def PolarizedClock (X : ℝ → ι → ℝ) (C : ContinuousBracket ι T)
    (A : ι → ℝ → ℝ) (D : ι → ι → ℝ → ℝ) : Prop :=
  ∀ i j a b, 0 ≤ a → a ≤ b → b ≤ T →
    (∫ s in Ioc a b, C.density i j s ∂C.clock) +
      (∑' s : Ioc 0 T, (Ioc a b).indicator (fun _ => jumpValue T X (incrementProduct i j) s) s) =
        (D i j b - A i b - A j b) / 2 - (D i j a - A i a - A j a) / 2

private theorem crossSum_bound (x y a b d : ℝ → ℝ) {n : ℕ} {M : ℝ}
    (h1 : prefixError T x a n ≤ M) (h2 : prefixError T y b n ≤ M)
    (h3 : prefixError T (x+y) d n ≤ M) {r : ℕ} (hr : r ≤ n+1) :
    |crossSum T x y n r -
      (d (itoNode T n r) - a (itoNode T n r) - b (itoNode T n r)) / 2| ≤ 3*M/2 := by
  have ha := (norm_le_prefixError x a n hr).trans h1
  have hb := (norm_le_prefixError y b n hr).trans h2
  have hd := (norm_le_prefixError (x+y) d n hr).trans h3
  rw [qsum_add] at hd
  simp only [Real.norm_eq_abs,abs_le] at ha hb hd ⊢
  constructor <;> linarith

theorem PolarizedClock.bracketError_le (hp : PolarizedClock X C A D) (hT : 0 < T)
    {n : ℕ} {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ i, prefixError T (fun s => X s i) (A i) n ≤ M)
    (hd : ∀ i j, prefixError T ((fun s => X s i) + (fun s => X s j)) (D i j) n ≤ M) :
    bracketError T X C n ≤ 3*M := by
  let R : ℝ≥0 := ⟨3*M,by positivity⟩
  unfold bracketError
  change _ ≤ (R : ℝ)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  rintro ⟨i,j,u,v⟩ _
  rw [← NNReal.coe_le_coe,coe_nnNorm]
  change ‖_‖ ≤ 3*M
  have hu := Nat.le_of_lt_succ u.isLt
  have hv := Nat.le_of_lt_succ v.isLt
  rcases le_total u.val v.val with h|h
  · rw [taggedSum_crossSum hT _ _ _ h hv,
      hp i j _ _ (itoNode_mem hT hu).1 ((itoNode_mono hT n).monotone h) (itoNode_mem hT hv).2,
      Real.norm_eq_abs]
    have hi := crossSum_bound _ _ _ _ _ (ha i) (ha j) (hd i j) hu
    have hj := crossSum_bound _ _ _ _ _ (ha i) (ha j) (hd i j) hv
    simp only [abs_le] at hi hj ⊢
    constructor <;> linarith
  · have hl := (itoNode_mono hT n).monotone h
    simp [Ico_eq_empty_of_le hl,Ioc_eq_empty_of_le hl,taggedSum]
    positivity

end LevyIntegration.Ito
