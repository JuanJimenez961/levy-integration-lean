module

public import LevyIntegration.Calculus.Limit
public import LevyIntegration.Calculus.Weights

@[expose] public section

/-! # Stochastic integrals of continuous functions of the left limits -/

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

def weightedSums (T : ℝ) (V : ι → ℝ≥0 → Ω → ℝ) (w : (ι → ℝ) → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range (n+1), (fun ω => w (vectorPath V ω (itoNode T n k))) *
    (X (itoNode T n (k+1)).toNNReal - X (itoNode T n k).toNNReal)

variable [Fintype ι]

omit [Fintype ι] in
theorem vectorPath_adapted (ha : ∀ i, Adapted ξ.F (V i)) (t : ℝ) :
    Measurable[ξ.F t.toNNReal] (fun ω => vectorPath V ω t) := by
  let : MeasurableSpace Ω := ξ.F t.toNNReal
  exact Measurable.of_eval fun i => ha i t.toNNReal

theorem IntegralLaws.stepWeight (L : ξ.IntegralLaws R) (hx : ∀ t, R (upTo t H) (X t))
    (ha : ∀ i, Adapted ξ.F (V i)) (hw : Continuous w) (hT : 0 < T) (n : ℕ) :
    R (Noise.stepWeight d T V w n * H) (weightedSums T V w X n) := by
  rw [Noise.stepWeight,Finset.sum_mul]
  refine L.finset_sum _ (fun k => L.increment hx (Real.toNNReal_mono ?_) ?_)
  · exact ((itoNode_mono hT n) k.lt_succ_self).le
  · exact hw.measurable.comp (vectorPath_adapted ha _)

omit m [Fintype ι] in
theorem upTo_mul_left (t : ℝ≥0) (H G : Field d Ω) : upTo t (G*H) = upTo t G * H := by
  funext z
  simp only [upTo,Pi.mul_apply,indicator]
  split <;> simp

theorem IntegralLaws.firstOrder (L : ξ.IntegralLaws R) (hp : ξ.Predictable H)
    (hx : ∀ t, R (upTo t H) (X t)) (ha : ∀ i, Adapted ξ.F (V i))
    (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω)) (hw : Continuous w) (hT : 0 < T) :
    ∃ I, R (upTo T.toNNReal (leftWeight d V w * H)) I ∧
      TendstoInMeasure P (weightedSums T V w X) atTop I := by
  refine L.limit_pathwise (hx T.toNNReal) (((leftWeight_predictable ha hw).mul hp).upTo _)
    (L.stepWeight hx ha hw hT) ?_
  filter_upwards [hc] with ω hω
  constructor
  · intro y
    rw [upTo_mul_left]
    exact (stepWeight_tendsto hT hw (z := (y,ω)) hω).mul_const _
  obtain ⟨c,hc'⟩ := stepWeight_bounded (d := d) hT hw hω
  refine ⟨c,fun n y => ?_⟩
  by_cases hy : y.1 ∈ Ioc 0 T
  · have he : upTo T.toNNReal H (y,ω) = H (y,ω) := by
      unfold upTo
      rw [Real.coe_toNNReal _ hT.le]
      apply indicator_of_mem
      exact hy
    rw [he,Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hc' n y) (abs_nonneg _)
  · have he : upTo T.toNNReal H (y,ω) = 0 := by
      unfold upTo
      rw [Real.coe_toNNReal _ hT.le]
      apply indicator_of_notMem
      exact hy
    rw [he,Pi.mul_apply,stepWeight_outside hT V w n (y,ω) hy]
    simp

end LevyIntegration.Noise
