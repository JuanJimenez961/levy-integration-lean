module

public import LevyIntegration.SpatialDaniell.Mean
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # Deterministic time signs do not distinguish spatial fibers -/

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

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

open Ito

variable {t : ℝ} {n : ℕ}

def signWeight (t : ℝ) (n : ℕ) (s : Fin (n+1) → Bool) (u : ℝ) : ℝ :=
  ∑ i, (if s i then 1 else -1) *
    (Ioc (itoNode t n i) (itoNode t n (i.val+1))).indicator 1 u

theorem sign_measurable (t : ℝ) (n : ℕ) (s : Fin (n+1) → Bool) :
    Measurable (signWeight t n s) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul
    (measurable_one.indicator measurableSet_Ioc)

theorem sign_bound (ht : 0 < t) (n : ℕ) (s : Fin (n+1) → Bool) (u : ℝ) :
    |signWeight t n s u| ≤ 1 := by
  let A := fun i : Fin (n+1) => Ioc (itoNode t n i) (itoNode t n (i.val+1))
  unfold signWeight
  by_cases h : ∃ i, u ∈ A i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [indicator_of_mem hi,Pi.one_apply,mul_one]
      split <;> simp
    intro j _ hj
    have hu : u ∉ A j := fun he => hj (Fin.ext (grid_cell_unique ht he hi))
    rw [indicator_of_notMem hu,mul_zero]
  push Not at h
  rw [Finset.sum_eq_zero (fun i _ => by rw [indicator_of_notMem (h i),mul_zero])]
  simp

def signed (t : ℝ) (n : ℕ) (s : Fin (n+1) → Bool) (H : Integrand E Ω) : Integrand E Ω :=
  fun q => signWeight t n s q.1.1 * H q

theorem signed_predictable (hp : Measurable[predictableSpace ξ E] H)
    (t : ℝ) (n : ℕ) (s : Fin (n+1) → Bool) :
    Measurable[predictableSpace ξ E] (signed t n s H) :=
  ((sign_measurable t n s).comp (point_predictable ξ).fst).mul hp

omit m [MeasurableSpace E] in
theorem signed_dom (ht : 0 < t) (s : Fin (n+1) → Bool) (q : (ℝ × E) × Ω) :
    |signed t n s H q| ≤ |H q| := by
  rw [signed,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound ht n s _)

omit m in
theorem pull_signed (T : Transport d μ) (H : Integrand E Ω) (ht : 0 < t)
    (s : Fin (n+1) → Bool) :
    T.pull (signed t n s H) = ∑ i, (if s i then (1:ℝ) else -1) •
      (upTo (itoNode t n (i.val+1)).toNNReal (T.pull H) -
        upTo (itoNode t n i).toNNReal (T.pull H)) := by
  funext ⟨y,ω⟩
  have he : T.pull (signed t n s H) (y,ω) = signWeight t n s y.1 * T.pull H (y,ω) := by
    by_cases hy : y ∈ T.domain
    · rw [T.pull_inside _ hy,T.pull_inside _ hy]; rfl
    rw [T.pull_outside _ hy,T.pull_outside _ hy,mul_zero]
  rw [he,signWeight,Finset.sum_mul,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := (itoNode_mem ht i.isLt.le).1
  have hb := (itoNode_mem ht (show i.val+1 ≤ n+1 from i.isLt)).1
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,upTo,indicator,mem_Ioc,mem_ofPred_eq,
    Pi.one_apply,Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb]
  have hab := (itoNode_mono ht n) i.val.lt_succ_self
  split_ifs <;> grind

theorem signed_integral (hx : B.IsProcess (T.pull H) X) (ht : 0 < t)
    (s : Fin (n+1) → Bool) :
    B.IsIntegral (T.pull (signed t n s H)) (fun ω => ∑ i,
      if s i then delta t (realPath X ω) n i else -delta t (realPath X ω) n i) := by
  let V := fun i : Fin (n+1) => X (itoNode t n (i.val+1)).toNNReal - X (itoNode t n i).toNNReal
  let a := fun i => if s i then (1:ℝ) else -1
  have e : (fun ω => ∑ i, if s i then delta t (realPath X ω) n i else
      -delta t (realPath X ω) n i) = ∑ i, a i • V i := by
    funext ω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => by simp [delta,realPath,V,a,ite_mul]
  rw [T.pull_signed H ht s,e]
  exact B.laws.finset_sum Finset.univ (fun i =>
    ((hx.value (itoNode t n (i.val+1)).toNNReal).sub
      (hx.value (itoNode t n i).toNNReal)).smul (a i))

end Transport
end Spatial
end LevyIntegration
