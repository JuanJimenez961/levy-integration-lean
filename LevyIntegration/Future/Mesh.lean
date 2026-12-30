module

public import LevyIntegration.Future.Survival
public import LevyIntegration.Ito.Grid

@[expose] public section

/-! # The largest oscillation on a deterministic mesh for a bounded continuous process -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace VoidLaw

variable {M : ℝ≥0 → Ω → ℂ} {T K : ℝ}

def node (s : ℝ≥0) (T : ℝ) (n i : ℕ) := s + (itoNode T n i).toNNReal

@[simp] theorem node_zero (s : ℝ≥0) (T : ℝ) (n : ℕ) : node s T n 0 = s := by
  simp [node]

@[simp] theorem node_last (s : ℝ≥0) (T : ℝ) (n : ℕ) : node s T n (n+1) = s + T.toNNReal := by
  simp [node]

theorem node_mono (s : ℝ≥0) (hT : 0 < T) (n : ℕ) : Monotone (node s T n) :=
  fun _ _ h => add_le_add_right (Real.toNNReal_mono ((itoNode_mono hT n).monotone h)) _

def oscillation (s : ℝ≥0) (T : ℝ) (M : ℝ≥0 → Ω → ℂ) (n : ℕ) (ω : Ω) :=
  NNReal.toReal <| (Finset.range (n+1)).sup fun i =>
    ‖M (node s T n (i+1)) ω - M (node s T n i) ω‖₊

omit m in
theorem nonneg (s : ℝ≥0) (T : ℝ) (M : ℝ≥0 → Ω → ℂ) (n : ℕ) (ω : Ω) :
    0 ≤ oscillation s T M n ω := NNReal.coe_nonneg _

omit m in
theorem inc_le (s : ℝ≥0) (T : ℝ) (M : ℝ≥0 → Ω → ℂ) {n i : ℕ} (hi : i < n+1) (ω : Ω) :
    ‖M (node s T n (i+1)) ω - M (node s T n i) ω‖ ≤ oscillation s T M n ω := by
  rw [oscillation,← coe_nnNorm,NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i => ‖M (node s T n (i+1)) ω - M (node s T n i) ω‖₊)
    (Finset.mem_range.mpr hi)

omit m in
theorem upper {ω : Ω} {n : ℕ} (hK : 0 ≤ K)
    (h : ∀ i < n+1, ‖M (node s T n (i+1)) ω - M (node s T n i) ω‖ ≤ K) :
    oscillation s T M n ω ≤ K := by
  rw [oscillation,← Real.coe_toNNReal K hK,NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i hi
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hK,coe_nnNorm]
  exact h i (Finset.mem_range.mp hi)

omit m in
theorem bounded (s : ℝ≥0) (T : ℝ) (hK : 0 ≤ K) (hb : ∀ t ω, ‖M t ω‖ ≤ K) (n : ℕ) (ω : Ω) :
    ‖oscillation s T M n ω‖ ≤ K+K := by
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg ..)]
  exact upper (add_nonneg hK hK) fun _ _ =>
    (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))

theorem measurable (s : ℝ≥0) (T : ℝ) (ha : Adapted ξ.F M) (n : ℕ) :
    Measurable (oscillation s T M n) := by
  have hm (t) : Measurable (M t) := (ha t).mono (ξ.F.le t) le_rfl
  unfold oscillation
  apply measurable_coe_nnreal_real.comp
  generalize Finset.range (n+1) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sup_insert]
    exact ((hm _).sub (hm _)).nnNorm.max ih

omit m in
theorem vanish (s : ℝ≥0) (hT : 0 < T) {ω : Ω} (hc : Continuous (fun t => M t ω)) :
    Tendsto (fun n => oscillation s T M n ω) atTop (𝓝 0) := by
  have h : Continuous (fun x : ℝ => M (s + x.toNNReal) ω) :=
    hc.comp (continuous_const.add continuous_real_toNNReal)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (h.continuousOn (s := Icc 0 T))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [(itoMesh_tendsto T).eventually (gt_mem_nhds hd)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg ..)]
  refine lt_of_le_of_lt (upper (half_pos hε).le ?_) (half_lt_self hε)
  intro i hi
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hh _ (itoNode_mem hT hi) _ (itoNode_mem hT hi.le)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((itoNode_mono hT n) i.lt_succ_self).le),
    itoNode_succ,add_sub_cancel_left]
  exact hn

theorem mean_vanish (s : ℝ≥0) (hT : 0 < T) (ha : Adapted ξ.F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖M t ω‖ ≤ K) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, oscillation s T M n ω ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  have h := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (fun _ => K+K) (fun n => (measurable s T ha n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (bounded s T hK hb n))
    ((ae_restrict_of_ae hc).mono fun _ h => vanish s hT h)
  simpa only [integral_zero] using h

end VoidLaw
end LevyIntegration.Noise
