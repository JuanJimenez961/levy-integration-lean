module

public import LevyIntegration.DaniellCalculus.Trim

@[expose] public section

/-! # Positive semidefiniteness of all continuous covariation increments -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {ι : Type*} [Fintype ι] {V : ℝ → ι → ℝ} {k : ℕ → ℕ}
    {C : ContinuousBracket ι T} {a b : ℝ}

/-- Symmetry and nonnegative quadratic form, stated without choosing a
basis beyond the finite family of coordinates. -/
structure PositiveMatrix (A : ι → ι → ℝ) : Prop where
  symmetric : ∀ i j, A i j = A j i
  positive : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * A i j

namespace PositiveMatrix

theorem limit {A : ℕ → ι → ι → ℝ} {B : ι → ι → ℝ} (ha : ∀ n, PositiveMatrix (A n))
    (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) : PositiveMatrix B := by
  constructor
  · intro i j
    exact tendsto_nhds_unique ((h i j).congr fun n => (ha n).symmetric i j) (h j i)
  intro v
  exact ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h i j).const_mul (v i*v j)) fun n => (ha n).positive v

theorem sum {A : ℕ → ι → ι → ℝ} (s : Finset ℕ) (h : ∀ n, PositiveMatrix (A n)) :
    PositiveMatrix (fun i j => ∑ n ∈ s, A n i j) := by
  constructor
  · intro i j
    exact Finset.sum_congr rfl fun n _ => (h n).symmetric i j
  intro v
  simp only [Finset.mul_sum]
  have he (i) : (∑ j, ∑ n ∈ s, v i * v j * A n i j) =
      ∑ n ∈ s, ∑ j, v i * v j * A n i j := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun n _ => (h n).positive v

theorem rank_one (x : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    PositiveMatrix (fun i j => c * (x i * x j)) := by
  constructor
  · intro i j
    rw [mul_comm (x i)]
  intro v
  convert mul_nonneg hc (sq_nonneg (∑ i, v i * x i)) using 1
  rw [sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem grid (T : ℝ) (V : ℝ → ι → ℝ) (a b : ℝ) (q n : ℕ) :
    PositiveMatrix (fun i j => taggedGrid T V a b (smallProduct q i j) n) := by
  unfold taggedGrid taggedSum cellValue
  apply sum
  intro u
  let x := V (itoNode T n u)
  let y := V (itoNode T n (u+1))
  have ht : 0 ≤ 1 - trim q x y := sub_nonneg.mpr (min_le_left _ _)
  have he : 0 ≤ (Ico a b).indicator (fun _ => (1:ℝ)) (itoNode T n u) := by
    unfold indicator
    split <;> norm_num
  simp only [smallProduct,← mul_assoc]
  exact rank_one (y-x) (mul_nonneg he ht)

end PositiveMatrix

theorem HasRawCovariationAlong.positive_increment (h : HasRawCovariationAlong V C k)
    (hk : StrictMono k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    PositiveMatrix (fun i j => C.entry i j b - C.entry i j a) := by
  apply PositiveMatrix.limit (A := trimmedEntry C V a b) _ (h.entry_limit hk a b)
  intro q
  exact PositiveMatrix.limit (A := fun n i j =>
    taggedGrid T V a b (smallProduct q i j) (k n)) (fun n => .grid _ _ _ _ _ _)
    (h.small_limit hk ha hab hb q)

end LevyIntegration.Ito
