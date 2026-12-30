module

public import LevyIntegration.Process.Uniform
import all LevyIntegration.Process.Uniform
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Continuous modification from a fourth-moment tail estimate

At depth n use intervals of length 32⁻ⁿ. Compare each left endpoint
with the 32 finer nodes in the same closed interval. The union bound
costs a factor of 32ⁿ, leaving a summable geometric majorant. The
rightmost comparison also controls the discontinuities of the step
approximations.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.GridContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

private def node (n k : ℕ) : ℝ≥0 := k / (32:ℝ≥0)^n

private def idx (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ) * (32:ℝ)^n⌋₊

private theorem idx_lt {N : ℕ} {t : ℝ≥0} (ht : t < N) (n : ℕ) :
    idx n t < N * 32^n := by
  apply (Nat.floor_lt (by positivity : 0 ≤ (t:ℝ) * (32:ℝ)^n)).mpr
  push_cast
  exact mul_lt_mul_of_pos_right (by exact_mod_cast ht) (by positivity)

private theorem loc (n : ℕ) (t : ℝ≥0) :
    node n (idx n t) ≤ t ∧ (t:ℝ) - node n (idx n t) ≤ (1/32:ℝ)^n := by
  rw [← NNReal.coe_le_coe]
  simp only [node,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat]
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  rw [div_pow,one_pow,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),add_comm]
  exact (Nat.lt_floor_add_one _).le

private theorem refine_idx (n : ℕ) (t : ℝ≥0) :
    ∃ i ∈ Finset.range 33, idx (n+1) t = 32 * idx n t + i := by
  have hl : 32 * idx n t ≤ idx (n+1) t := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ,← mul_assoc,mul_comm _ (32:ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have hu : idx (n+1) t < 32 * idx n t + 32 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (t:ℝ) * (32:ℝ)^(n+1))).mpr
    push_cast
    rw [pow_succ,← mul_assoc,mul_comm _ (32:ℝ),← mul_add_one]
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (by norm_num)
  exact ⟨idx (n+1) t - 32 * idx n t, Finset.mem_range.mpr (by omega), by omega⟩

private theorem near_idx {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hd : dist s t < (1/32:ℝ)^n) : idx n t = idx n s ∨ idx n t = idx n s + 1 := by
  have hl : idx n s ≤ idx n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ t from hst) (by positivity))
  have hu : idx n t < idx n s + 2 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (t:ℝ) * (32:ℝ)^n)).mpr
    rw [NNReal.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (show (s:ℝ) ≤ t from hst)),div_pow,one_pow,lt_div_iff₀ (by positivity),sub_mul] at hd
    push_cast
    unfold idx
    linarith [Nat.lt_floor_add_one ((s:ℝ) * (32:ℝ)^n)]
  omega

private theorem node_step (n k : ℕ) :
    node (n+1) (32*k+32) = node n (k+1) := by
  apply NNReal.eq
  simp only [node,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast]
  push_cast
  rw [pow_succ]
  field_simp

private theorem node_gap (n k i : ℕ) (hi : i ∈ Finset.range 33) :
    node n k ≤ node (n+1) (32*k+i) ∧
      (node (n+1) (32*k+i) : ℝ) - node n k ≤ (1/32:ℝ)^n := by
  have hh : (i:ℝ) ≤ 32 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← NNReal.coe_le_coe]
  simp only [node,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast]
  push_cast
  rw [pow_succ,div_pow,one_pow]
  constructor <;> field_simp <;> linarith

private theorem bc [IsFiniteMeasure P] {E : ℕ → Set Ω} {C r : ℝ} (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hr' : r < 1) (h : ∀ n, P.real (E n) ≤ C * r^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  have hs := (summable_geometric_of_lt_one hr hr').mul_left C
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun n => ?_ :
    ∀ n, P (E n) ≤ ENNReal.ofReal (C * r^n)))
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  · simpa [measureReal_def] using ENNReal.ofReal_le_ofReal (h n)

private def Good (X : ℝ≥0 → Ω → ℝ) (N n : ℕ) (ω : Ω) : Prop :=
  ∀ k ∈ Finset.range (N * 32^n), ∀ i ∈ Finset.range 33,
    |X (node n k) ω - X (node (n+1) (32*k+i)) ω| ≤ (1/2:ℝ)^n

private theorem good_ae [IsFiniteMeasure P] {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → (t:ℝ)-s ≤ (1/32:ℝ)^n →
      P.real {ω | (1/2:ℝ)^n < |X s ω - X t ω|} ≤ C * (1/64:ℝ)^n) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Good X N n ω := by
  let A := fun n k i : ℕ =>
    {ω | (1/2:ℝ)^n < |X (node n k) ω - X (node (n+1) (32*k+i)) ω|}
  let B := fun n => ⋃ k ∈ Finset.range (N*32^n), ⋃ i ∈ Finset.range 33, A n k i
  have hb n : P.real (B n) ≤ (N*33*C) * (1/2:ℝ)^n := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (N*32^n), ∑ _i ∈ Finset.range 33, C * (1/64:ℝ)^n := by
        refine Finset.sum_le_sum fun k _ =>
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        exact h n _ _ (node_gap n k i hi).1 (node_gap n k i hi).2
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        push_cast
        rw [show (1/2:ℝ) = 32 * (1/64) by norm_num, mul_pow]
        ring
  filter_upwards [bc (by positivity) (by norm_num) (by norm_num) hb] with ω hω
  filter_upwards [hω] with n hn
  exact fun k hk i hi => le_of_not_gt fun ha =>
    hn (mem_iUnion₂.mpr ⟨k,hk,mem_iUnion₂.mpr ⟨i,hi,ha⟩⟩)


private def limit (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  limUnder atTop (fun n => X (node n (idx n t)) ω)

omit [MeasurableSpace Ω] in
private theorem adjacent {ω : Ω} {N n : ℕ} (hg : Good X N n ω) {s t : ℝ≥0}
    (hs : s < N) (hst : s ≤ t) (hd : dist s t < (1/32:ℝ)^n) :
    |X (node n (idx n s)) ω - X (node n (idx n t)) ω| ≤ (1/2:ℝ)^n := by
  rcases near_idx hst hd with h|h
  · rw [h,sub_self,abs_zero]
    positivity
  rw [h,← node_step]
  exact hg _ (Finset.mem_range.mpr (idx_lt hs n)) 32 (by decide)

omit [MeasurableSpace Ω] in
private theorem continuous_limit {ω : Ω}
    (hg : ∀ N, ∀ᶠ n in atTop, Good X N n ω) :
    Continuous (fun t => limit X t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hu : TendstoUniformlyOn (fun n s => X (node n (idx n s)) ω)
      (fun s => limit X s ω) atTop (Iio (N:ℝ≥0)) := by
    apply uniform_geometric_tail
    filter_upwards [hg N] with n hn
    intro s hs
    obtain ⟨i,hi,he⟩ := refine_idx n s
    rw [he]
    exact hn _ (Finset.mem_range.mpr (idx_lt hs n)) _ hi
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨n,hn,hg',hn'⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu _ hε').and
    ((hg N).and (hz.eventually_lt_const hε'))).exists
  filter_upwards [Iio_mem_nhds hN,Metric.ball_mem_nhds t (by positivity : (0:ℝ) < (1/32)^n)]
    with s hs hst
  have hclose : dist (X (node n (idx n s)) ω) (X (node n (idx n t)) ω) ≤ (1/2:ℝ)^n := by
    rw [Real.dist_eq]
    rcases le_total s t with h|h
    · exact adjacent hg' hs h hst
    rw [abs_sub_comm]
    exact adjacent hg' hN h (by rw [dist_comm]; exact hst)
  refine (dist_triangle _ (X (node n (idx n s)) ω) _).trans_lt ?_
  refine (add_le_add le_rfl (dist_triangle _ (X (node n (idx n t)) ω) _)).trans_lt ?_
  rw [dist_comm (X (node n (idx n t)) ω) (limit X t ω)]
  linarith [hn s hs,hn t hN]

/-- A continuous modification criterion with an explicit geometric tail.
Only estimates at deterministic pairs of times enter the hypothesis. -/
theorem exists_continuous [IsFiniteMeasure P] {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → (t:ℝ)-s ≤ (1/32:ℝ)^n →
      P.real {ω | (1/2:ℝ)^n < |X s ω - X t ω|} ≤ C * (1/64:ℝ)^n) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, X t =ᵐ[P] Y t) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
  refine ⟨limit X,fun t => ?_,(ae_all_iff.mpr (good_ae hc h)).mono
    (fun _ hω => continuous_limit hω)⟩
  have ha := bc hc (by norm_num) (by norm_num) (fun n => h n _ _ (loc n t).1 (loc n t).2)
  filter_upwards [ha] with ω hω
  have hl : Tendsto (fun n => X (node n (idx n t)) ω) atTop (𝓝 (X t ω)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    filter_upwards [hω,hz.eventually_lt_const hε] with n hn he
    rw [Real.dist_eq]
    exact (le_of_not_gt hn).trans_lt he
  exact hl.limUnder_eq.symm

end LevyIntegration.GridContinuity
