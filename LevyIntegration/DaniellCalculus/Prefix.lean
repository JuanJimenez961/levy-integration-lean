module

public import LevyIntegration.Rules.Localization
public import LevyIntegration.StochasticExponential.Weights
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # Predictable left sums stopped at any grid node -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

def leftStep (d : ℕ) (T : ℝ) (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) :=
  stepWeight d T (fun _ : Unit => Y) (fun v => v ()) n

def leftSum (T : ℝ) (Y X : ℝ≥0 → Ω → ℝ) (n r : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.range r, Y (itoNode T n i).toNNReal *
    (X (itoNode T n (i+1)).toNNReal - X (itoNode T n i).toNNReal)

omit m in
private theorem upTo_leftStep (hT : 0 < T) (d : ℕ) (Y : ℝ≥0 → Ω → ℝ)
    {n r : ℕ} (hr : r ≤ n+1) :
    upTo (itoNode T n r).toNNReal (leftStep d T Y n) =
      ∑ k ∈ Finset.range r, intervalWeight d (itoNode T n k).toNNReal
        (itoNode T n (k+1)).toNNReal (Y (itoNode T n k).toNNReal) := by
  let B k := intervalWeight d (itoNode T n k).toNNReal (itoNode T n (k+1)).toNNReal
    (Y (itoNode T n k).toNNReal)
  change upTo _ (∑ i ∈ Finset.range (n+1), B i) = ∑ k ∈ Finset.range r, B k
  funext z
  have hzero (k) (hk : k < n+1) (h : z.1.1 ∉ Ioc (itoNode T n k) (itoNode T n (k+1))) :
      B k z = 0 := by
    unfold B
    rw [intervalWeight,Real.coe_toNNReal _ (itoNode_mem hT hk.le).1,
      Real.coe_toNNReal _ (itoNode_mem hT hk).1]
    exact indicator_of_notMem h _
  rw [upTo,Real.coe_toNNReal _ (itoNode_mem hT hr).1,Finset.sum_apply]
  by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ itoNode T n r
  · rw [indicator_of_mem (show z ∈ {_z : ST d × Ω | 0 < _z.1.1 ∧ _z.1.1 ≤ itoNode T n r} from h),
      Finset.sum_apply]
    symm
    refine Finset.sum_subset (Finset.range_mono hr) fun k hk hk' => hzero k (Finset.mem_range.mp hk) ?_
    have hl := (itoNode_mono hT n).monotone (not_lt.mp (mt Finset.mem_range.mpr hk'))
    exact fun hz => (h.2.trans hl).not_gt hz.1
  rw [indicator_of_notMem (show z ∉ {_z : ST d × Ω | 0 < _z.1.1 ∧ _z.1.1 ≤ itoNode T n r} from h)]
  symm
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  refine hzero k (hk'.trans_le hr) (fun hz => h ?_)
  exact Ioc_subset_Ioc (itoNode_mem hT (hk'.trans_le hr).le).1
    ((itoNode_mono hT n).monotone hk') hz

theorem IsProcess.prefix (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hT : 0 < T) {n r : ℕ} (hr : r ≤ n+1) :
    D.Integral (upTo (itoNode T n r).toNNReal (leftStep d T Y n * H)) (leftSum T Y X n r) := by
  rw [upTo_mul_left,upTo_leftStep hT d Y hr,Finset.sum_mul]
  exact h.laws.finset_sum _ fun k => h.laws.increment hx.integral
    (Real.toNNReal_mono ((itoNode_mono hT n) k.lt_succ_self).le) (ha _)

omit m in
theorem qsum_leftSum (T : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (n r : ℕ) :
    qsum T (realPath X ω) n r =
      realPath X ω (itoNode T n r)^2 - X 0 ω ^ 2 - 2 * leftSum T X X n r ω := by
  induction r with
  | zero => simp [qsum,realPath,leftSum,itoNode_zero]
  | succ r ih =>
    rw [show qsum T (realPath X ω) n (r+1) = qsum T (realPath X ω) n r +
        delta T (realPath X ω) n r ^ 2 from Finset.sum_range_succ _ _,ih]
    simp only [delta,leftSum,Finset.sum_range_succ,realPath,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    ring

end SimpleRule
end LevyIntegration.Noise
