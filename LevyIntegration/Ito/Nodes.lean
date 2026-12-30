module

public import LevyIntegration.Ito.CovariationRaw
import all LevyIntegration.Ito.Grid
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Unweighted covariation on grid intervals

For càdlàg paths we compare sums with the bracket only at actual nodes.
For an arbitrary cut the corresponding node is the first one at or after
the cut. This convention keeps jumps on the correct side of both ends.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace LevyIntegration.Ito

variable {T a b : ℝ} {ι : Type*} [Fintype ι]
    {X : ℝ → ι → ℝ} {C : ContinuousBracket ι T} {k : ℕ → ℕ}

private theorem round_node (hT : 0 < T) (ha : a ∈ Icc 0 T) :
    ∃ r : ∀ n : ℕ, Fin (n+2),
      Tendsto (fun n => itoNode T n (r n)) atTop (𝓝 a) ∧
      (∀ n, a ≤ itoNode T n (r n)) ∧
      (∀ n u, a ≤ itoNode T n u ↔ itoNode T n (r n) ≤ itoNode T n u) := by
  rcases ha.1.eq_or_lt with e|h
  · subst a
    exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  choose r hr hs using grid_cell (show a ∈ Ioc 0 T from ⟨h,ha.2⟩)
  refine ⟨fun n => ⟨r n+1,Nat.succ_lt_succ (Finset.mem_range.mp (hr n))⟩,
    (grid_enclosing_tendsto hs).2.mono_right nhdsWithin_le_nhds,
    fun n => (hs n).2,fun n u => ⟨fun hu => ?_,(hs n).2.trans⟩⟩
  exact (itoNode_mono hT n).monotone ((itoNode_mono hT n).lt_iff_lt.mp
    ((hs n).1.trans_le hu))

private theorem cuts {l r : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 b)) (la : ∀ n, a ≤ l n) (rb : ∀ n, b ≤ r n)
    (t : ℝ) : ∀ᶠ n in atTop, t ∈ Ioc (l n) (r n) ↔ t ∈ Ioc a b := by
  have lower : ∀ᶠ n in atTop, l n < t ↔ a < t := by
    by_cases h : a < t
    · exact (hl.eventually (gt_mem_nhds h)).mono fun _ h' => iff_of_true h' h
    · exact Eventually.of_forall fun n => iff_of_false (fun h' => h ((la n).trans_lt h')) h
  have upper : ∀ᶠ n in atTop, t ≤ r n ↔ t ≤ b := by
    by_cases h : t ≤ b
    · exact Eventually.of_forall fun n => iff_of_true (h.trans (rb n)) h
    · exact (hr.eventually (gt_mem_nhds (lt_of_not_ge h))).mono fun _ h' =>
        iff_of_false (not_le.mpr h') h
  filter_upwards [lower,upper] with n hn hm using and_congr hn hm

private theorem interval_limit {l r : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 b)) (la : ∀ n, a ≤ l n) (rb : ∀ n, b ≤ r n)
    (ha : 0 ≤ a) (hrt : ∀ n, r n ≤ T) (hb : b ≤ T)
    {μ : Measure ℝ} {d : ℝ → ℝ} {j : Ioc 0 T → ℝ}
    (hd : IntegrableOn d (Ioc 0 T) μ) (hj : Summable j) :
    Tendsto (fun n => (∫ s in Ioc (l n) (r n), d s ∂μ) +
      ∑' s : Ioc 0 T, (Ioc (l n) (r n)).indicator (fun _ => j s) s) atTop
      (𝓝 ((∫ s in Ioc a b, d s ∂μ) + ∑' s : Ioc 0 T, (Ioc a b).indicator (fun _ => j s) s)) := by
  apply Tendsto.add
  · have eq (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ T) :
        (∫ s in Ioc u v, d s ∂μ) = ∫ s in Ioc 0 T, (Ioc u v).indicator d s ∂μ := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc hu hv)]
    simp_rw [fun n => eq (l n) (r n) (ha.trans (la n)) (hrt n),eq a b ha hb]
    apply tendsto_integral_of_dominated_convergence (fun s => ‖d s‖)
      (fun _ => hd.aestronglyMeasurable.indicator measurableSet_Ioc) hd.norm
    · exact fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
    · refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
      filter_upwards [cuts hl hr la rb t] with n hn
      by_cases ht : t ∈ Ioc a b <;> simp [hn,ht]
  · apply tendsto_tsum_of_dominated_convergence hj.norm
    · intro s
      apply tendsto_const_nhds.congr'
      filter_upwards [cuts hl hr la rb s] with n hn
      simp only [Set.indicator,hn]
    · exact Eventually.of_forall fun _ _ => norm_indicator_le_norm_self _ _

/-- Largest discrepancy of unweighted coordinate products over pairs of grid
nodes, including the jump products in the target bracket. -/
def bracketError (T : ℝ) (X : ℝ → ι → ℝ) (C : ContinuousBracket ι T) (n : ℕ) : ℝ :=
  ↑(Finset.univ.sup fun q : ι × ι × Fin (n+2) × Fin (n+2) =>
    let a := itoNode T n q.2.2.1
    let b := itoNode T n q.2.2.2
    let p := incrementProduct q.1 q.2.1
    ‖taggedSum T (cellValue T X p) ((Ico a b).indicator (fun _ => 1)) n -
      ((∫ s in Ioc a b, C.density q.1 q.2.1 s ∂C.clock) +
        ∑' s : Ioc 0 T, (Ioc a b).indicator (fun _ => jumpValue T X p s) s)‖₊)

private theorem norm_le_bracketError (X : ℝ → ι → ℝ) (C : ContinuousBracket ι T)
    (i j : ι) (n : ℕ) (u v : Fin (n+2)) :
    let a := itoNode T n u
    let b := itoNode T n v
    let p := incrementProduct i j
    ‖taggedSum T (cellValue T X p) ((Ico a b).indicator (fun _ => 1)) n -
      ((∫ s in Ioc a b, C.density i j s ∂C.clock) +
        ∑' s : Ioc 0 T, (Ioc a b).indicator (fun _ => jumpValue T X p s) s)‖ ≤
        bracketError T X C n := by
  dsimp only [bracketError]
  rw [← coe_nnNorm, NNReal.coe_le_coe]
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (i,j,u,v)))
  exact le_rfl

private theorem energy_of_bracketError (hT : 0 < T)
    (he : Tendsto (bracketError T X C ∘ k) atTop (𝓝 0)) :
    EnergyAlong T X k := by
  apply energyAlong_of_diagonal
  intro i
  obtain ⟨K,hK⟩ := he.bddAbove_range
  let p := incrementProduct i i
  let L := (∫ s in Ioc 0 T, C.density i i s ∂C.clock) +
    ∑' s : Ioc 0 T, (Ioc 0 T).indicator (fun _ => jumpValue T X p s) s
  refine ⟨K+L,?_⟩
  rintro _ ⟨m,rfl⟩
  have h := norm_le_bracketError X C i i (k m) 0 ⟨k m+1,by omega⟩
  simp only [Fin.val_zero,itoNode_zero,itoNode_last] at h
  have heq : taggedSum T (cellValue T X p) ((Ico 0 T).indicator (fun _ => 1)) (k m) =
      gridSum T X p (k m) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hm : itoNode T (k m) r ∈ Ico 0 T :=
      ⟨(itoNode_mem hT hr'.le).1,by simpa using itoNode_mono hT (k m) hr'⟩
    rw [indicator_of_mem hm,one_mul]
  change ‖taggedSum T (cellValue T X p) _ (k m) - L‖ ≤ _ at h
  rw [heq,Real.norm_eq_abs] at h
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans (h.trans (hK (mem_range_self m))))

private theorem interval_of_bracketError (hT : 0 < T) (hc : IsCadlag X) (hk : StrictMono k)
    (he : Tendsto (bracketError T X C ∘ k) atTop (𝓝 0)) (i j : ι)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    let p := incrementProduct i j
    Tendsto (taggedSum T (cellValue T X p) ((Ico a b).indicator (fun _ => 1)) ∘ k) atTop
      (𝓝 ((∫ t in Ioc a b, C.density i j t ∂C.clock) + ∑' s : Ioc 0 T,
        (Ioc a b).indicator (fun _ => jumpValue T X p s) s)) := by
  intro p
  obtain ⟨u,hu,ua,hu'⟩ := round_node hT (show a ∈ Icc 0 T from ⟨ha,hab.trans hb⟩)
  obtain ⟨v,hv,vb,hv'⟩ := round_node hT (show b ∈ Icc 0 T from ⟨ha.trans hab,hb⟩)
  have hj : Summable (jumpValue T X p) := by
    apply (energy_of_bracketError hT he).summable_jumps hk hT hc
    · unfold uncurry p incrementProduct
      fun_prop
    · refine fun _ => ⟨1,zero_le_one,fun x y _ _ => ?_⟩
      unfold p incrementProduct
      rw [one_mul,norm_mul,sq]
      exact mul_le_mul (norm_le_pi_norm (y-x) i) (norm_le_pi_norm (y-x) j)
        (norm_nonneg _) (norm_nonneg _)
  have ht := (interval_limit hu hv ua vb ha
    (fun n => (itoNode_mem hT (Nat.le_of_lt_succ (v n).isLt)).2) hb
    ((C.integrable i j).mono_set Ioc_subset_Icc_self) hj).comp hk.tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ht.sub he) (by simpa using ht.add he)
  all_goals
    intro n
    have h := norm_le_bracketError X C i j (k n) (u (k n)) (v (k n))
    have eq : taggedSum T (cellValue T X p) ((Ico a b).indicator (fun _ => 1)) (k n) =
        taggedSum T (cellValue T X p)
          ((Ico (itoNode T (k n) (u (k n))) (itoNode T (k n) (v (k n)))).indicator
            (fun _ => 1)) (k n) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht' : itoNode T (k n) t ∈ Ico a b ↔
          itoNode T (k n) t ∈ Ico (itoNode T (k n) (u (k n))) (itoNode T (k n) (v (k n))) :=
        and_congr (hu' _ _) (by rw [← not_le,← not_le,hv'])
      by_cases hm : itoNode T (k n) t ∈ Ico a b
      · rw [indicator_of_mem hm,indicator_of_mem (ht'.mp hm)]
      · rw [indicator_of_notMem hm,indicator_of_notMem (mt ht'.mpr hm)]
    simp only [Function.comp_apply,eq]
    dsimp only at h
    rw [Real.norm_eq_abs] at h
    linarith only [abs_le.mp h]

/-- Uniform control at the nodes implies the raw interval criterion,
including for cuts at discontinuities of the path. -/
theorem rawAlong_of_bracketError (hT : 0 < T) (hc : IsCadlag X) (hk : StrictMono k)
    (he : Tendsto (bracketError T X C ∘ k) atTop (𝓝 0)) :
    HasRawCovariationAlong X C k :=
  ⟨hT,hc,fun i j _ _ => interval_of_bracketError hT hc hk he i j⟩

end LevyIntegration.Ito
