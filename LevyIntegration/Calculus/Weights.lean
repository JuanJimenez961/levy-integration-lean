module

public import LevyIntegration.Calculus.Increments
public import LevyIntegration.Quadratic.Integration
public import LevyIntegration.Process.LeftLimit
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # Left endpoint approximations of predictable weights -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable {w : (ι → ℝ) → ℝ}

def leftWeight (d : ℕ) (V : ι → ℝ≥0 → Ω → ℝ) (w : (ι → ℝ) → ℝ) : Field d Ω :=
  fun z => w (fun i => leftEval (V i) z.1.1.toNNReal z.2)

def stepWeight (d : ℕ) (T : ℝ) (V : ι → ℝ≥0 → Ω → ℝ) (w : (ι → ℝ) → ℝ)
    (n : ℕ) : Field d Ω :=
  ∑ k ∈ Finset.range (n+1), intervalWeight d (itoNode T n k).toNNReal
    (itoNode T n (k+1)).toNNReal (fun ω => w (vectorPath V ω (itoNode T n k)))

theorem leftWeight_predictable [Fintype ι] (ha : ∀ i, Adapted ξ.F (V i)) (hw : Continuous w) :
    ξ.Predictable (leftWeight d V w) := by
  have hm : Measurable (fun (z : ST d × Ω) (i : ι) => leftEval (V i) z.1.1.toNNReal z.2) := by
    have h : Measurable (fun z : ST d × Ω => (z.1.1.toNNReal,z.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst.fst).prodMk measurable_snd
    refine Measurable.of_eval fun i => ?_
    have h' := (leftEval_measurable (ξ := ξ) (M := V i) (ha i)).comp h
    simp only [comp_def,uncurry] at h'
    exact h'
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have hp : Measurable[ξ.F.predictable] (fun (z : ℝ≥0 × Ω) (i : ι) => leftEval (V i) z.1 z.2) :=
    Measurable.of_eval fun i => by
      rw [show (fun c : ℝ≥0 × Ω => leftEval (V i) c.1 c.2) = uncurry (leftEval (V i)) by
        funext ⟨t,ω⟩
        rfl]
      exact leftEval_predictable (ξ := ξ) (M := V i) (ha i)
  refine ⟨hw.measurable.comp hm,?_⟩
  simp only [leftWeight,Real.toNNReal_coe]
  exact (hw.measurable.comp hp).comp measurable_fst

omit m in
theorem stepWeight_eval (hT : 0 < T) (V : ι → ℝ≥0 → Ω → ℝ) (w : (ι → ℝ) → ℝ)
    (n : ℕ) (z : ST d × Ω) {k : ℕ} (hk : k ∈ Finset.range (n+1))
    (hz : z.1.1 ∈ Ioc (itoNode T n k) (itoNode T n (k+1))) :
    stepWeight d T V w n z = w (vectorPath V z.2 (itoNode T n k)) := by
  rw [stepWeight,Finset.sum_apply,Finset.sum_eq_single_of_mem k hk]
  · rw [intervalWeight,Real.coe_toNNReal _ (itoNode_mem hT (Finset.mem_range.mp hk).le).1,
      Real.coe_toNNReal _ (itoNode_mem hT (Finset.mem_range.mp hk)).1,indicator_of_mem hz]
  intro l hl hne
  rw [intervalWeight,Real.coe_toNNReal _ (itoNode_mem hT (Finset.mem_range.mp hl).le).1,
    Real.coe_toNNReal _ (itoNode_mem hT (Finset.mem_range.mp hl)).1]
  exact indicator_of_notMem (fun h => hne (grid_cell_unique hT h hz)) _

omit m in
theorem stepWeight_outside (hT : 0 < T) (V : ι → ℝ≥0 → Ω → ℝ) (w : (ι → ℝ) → ℝ)
    (n : ℕ) (z : ST d × Ω) (hz : z.1.1 ∉ Ioc 0 T) :
    stepWeight d T V w n z = 0 := by
  rw [stepWeight,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro l hl
  have hu := itoNode_mem hT (Finset.mem_range.mp hl).le
  have hv := itoNode_mem hT (Finset.mem_range.mp hl)
  rw [intervalWeight,Real.coe_toNNReal _ hu.1,Real.coe_toNNReal _ hv.1]
  exact indicator_of_notMem (fun h => hz (Ioc_subset_Ioc hu.1 hv.2 h)) _

omit m in
theorem leftWeight_eq (w : (ι → ℝ) → ℝ) {z : ST d × Ω}
    (hc : ∀ i, IsCadlag (fun t => V i t z.2)) (hz : 0 < z.1.1) :
    leftWeight d V w z = w (leftLim (vectorPath V z.2) z.1.1) := by
  rw [vectorPath_leftLim hc hz]
  exact congrArg w (funext fun i => leftEval_eq_leftLim (hc i) (Real.toNNReal_pos.mpr hz))

omit m in
theorem stepWeight_tendsto (hT : 0 < T) (hw : Continuous w) {z : ST d × Ω}
    (hc : ∀ i, IsCadlag (fun t => V i t z.2)) :
    Tendsto (fun n => stepWeight d T V w n z) atTop
      (𝓝 (upTo T.toNNReal (leftWeight d V w) z)) := by
  simp only [upTo,Real.coe_toNNReal _ hT.le]
  by_cases hz : z.1.1 ∈ Ioc 0 T
  · rw [indicator_of_mem (show z ∈ {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ T} from hz),
      leftWeight_eq w hc hz.1]
    choose k hk hs using grid_cell hz
    refine ((hw.tendsto _).comp (((vectorPath_cadlag hc).tendsto_nhdsLT_leftLim _).comp
      (grid_enclosing_tendsto hs).1)).congr' ?_
    exact Eventually.of_forall fun n => (stepWeight_eval hT V w n z (hk n) (hs n)).symm
  rw [indicator_of_notMem (show z ∉ {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ T} from hz)]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (stepWeight_outside hT V w n z hz).symm)

omit m in
theorem stepWeight_bounded (hT : 0 < T) (hw : Continuous w) {ω : Ω}
    (hc : ∀ i, IsCadlag (fun t => V i t ω)) :
    ∃ c : ℝ, ∀ n (y : ST d), |stepWeight d T V w n (y,ω)| ≤ c := by
  obtain ⟨c,hc'⟩ := (isBounded_image_of_isCadlag_of_isCompact
    ((vectorPath_cadlag hc).continuous_comp hw) (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  refine ⟨max c 0,fun n y => ?_⟩
  by_cases hy : y.1 ∈ Ioc 0 T
  · obtain ⟨k,hk,hz⟩ := grid_cell hy n
    rw [stepWeight_eval hT V w n (y,ω) hk hz,← Real.norm_eq_abs]
    exact (hc' _ ⟨_,itoNode_mem hT (Finset.mem_range.mp hk).le,rfl⟩).trans (le_max_left _ _)
  rw [stepWeight_outside hT V w n (y,ω) hy,abs_zero]
  exact le_max_right _ _

end LevyIntegration.Noise
