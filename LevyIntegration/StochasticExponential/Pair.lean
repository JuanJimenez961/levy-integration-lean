module

public import LevyIntegration.StochasticExponential.Equation

@[expose] public section

/-! # Covariation and jumps of the driver and a solution -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

namespace SolvesExponential

def pair (X Y : ℝ≥0 → Ω → ℝ) (i : Bool) : ℝ≥0 → Ω → ℝ :=
  if i then fun t ω => Y t ω - 1 else X

def fields (H : Field d Ω) (Y : ℝ≥0 → Ω → ℝ) (i : Bool) : Field d Ω :=
  if i then lag d Y * H else H

omit m in
theorem pair_left (X : ℝ≥0 → Ω → ℝ) {ω : Ω} (hu : IsCadlag (fun t => X t ω))
    (hv : IsCadlag (fun t => Y t ω)) {s : ℝ} (hs : 0 < s) :
    1 + leftLim (vectorPath (pair X Y) ω) s true = leftEval Y s.toNNReal ω := by
  have hc (i : Bool) : IsCadlag (fun t => pair X Y i t ω) := by
    cases i
    · exact hu
    exact hv.sub continuous_const.isCadlag
  rw [vectorPath_leftLim hc hs,leftEval_eq_leftLim hv (Real.toNNReal_pos.mpr hs)]
  change 1 + leftLim (fun t => Y t ω - 1) s.toNNReal = _
  let _ : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,Real.toNNReal_pos.mpr hs⟩
  have he := leftLim_eq_of_tendsto ((hv.tendsto_nhdsLT_leftLim s.toNNReal).sub_const 1)
  rw [he,add_sub_cancel]

omit m in
theorem slice_linear (H : Field d Ω) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (μ : Measure (Mark d))
    (s : ℝ) : sliceValue μ (jump (lag d Y * H) ω) s =
      leftEval Y s.toNNReal ω * sliceValue μ (jump H ω) s := by
  rw [sliceValue,sliceValue,← integral_const_mul]
  apply setIntegral_congr_fun (measurable_markTime (measurableSet_singleton s))
  intro z hz
  change z.1.1 = s at hz
  change leftEval Y z.1.1.toNNReal ω * H (z.1,ω) * z.2 =
    leftEval Y s.toNNReal ω * (H (z.1,ω) * z.2)
  rw [hz,mul_assoc]

omit m in
theorem pair_zero {ω : Ω} (hu : IsCadlag (fun t => X t ω))
    (hv : IsCadlag (fun t => Y t ω)) (H : Field d Ω) {s : ℝ} (hs : 0 < s) (x : Space d) :
    (0 : Field d Ω) ((s,x),ω) =
      gradientField (pair X Y) reverseTest (fields H Y) ((s,x),ω) := by
  have hl : 1 + leftEval (pair X Y true) s.toNNReal ω = leftEval Y s.toNNReal ω := by
    have hc (i : Bool) : IsCadlag (fun t => pair X Y i t ω) := by
      cases i
      · exact hu
      exact hv.sub continuous_const.isCadlag
    have he := pair_left X hu hv hs
    rw [vectorPath_leftLim hc hs] at he
    rw [leftEval_eq_leftLim (hc true) (Real.toNNReal_pos.mpr hs)]
    exact he
  simp only [Pi.zero_apply,gradientField,reverse_derivative,hl,fields,Bool.false_eq_true,
    ite_false,ite_true,Pi.mul_apply,lag,leftWeight,sub_self,mul_zero]

end SolvesExponential
end MixedBasis

namespace GaussianWhite.SolvesPairExponential
open MixedBasis.SolvesExponential

variable {W : ξ.GaussianWhite}

theorem pair_process (hy : W.SolvesPairExponential H G Y) (hx : W.PairProcess H G X) (i : Bool) :
    W.PairProcess (fields H Y i) (fields G Y i) (pair X Y i) := by
  cases i
  · exact hx
  exact hy.equation

theorem pair_right (hy : W.SolvesPairExponential H G Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (i : Bool) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun t => pair X Y i t ω) := by
  cases i
  · exact hr
  exact hy.right.mono fun _ h t => (h t).sub continuousWithinAt_const

theorem pair_jumps (hy : W.SolvesPairExponential H G Y) (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s →
      let V := vectorPath (pair X Y) ω
      V s true - leftLim V s true = (1 + leftLim V s true) * (V s false - leftLim V s false) := by
  filter_upwards [GaussianWhite.pair_jumps (hy.pair_process hx) (hy.pair_right hr),
    hx.cadlag hr,hy.cadlag] with ω hj hu hv
  intro s hs
  dsimp only
  rw [hj s hs true,hj s hs false,pair_left X hu hv hs]
  exact slice_linear H Y ω (ξ.N ω) s

theorem pair_density (hy : W.SolvesPairExponential H G Y)
    (hu : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s →
      let V := vectorPath (pair X Y) ω
      let D := covariationDensity (fields G Y) ω
      D false true s = (1 + leftLim V s true) * D false false s ∧
        D true false s = (1 + leftLim V s true) * D false false s := by
  filter_upwards [hu,hy.cadlag] with ω hx hv
  intro s hs
  dsimp only
  rw [pair_left X hx hv hs]
  simp only [covariationDensity,density,fields,Bool.false_eq_true,ite_false,ite_true,
    Pi.mul_apply,← integral_const_mul]
  constructor <;> apply integral_congr_ae <;> refine ae_of_all _ fun x => ?_
  all_goals
    change _ = leftEval Y s.toNNReal ω * _
    simp only [lag,leftWeight]
    ring

theorem zero_gradient (hy : W.SolvesPairExponential H G Y) (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.PairProcess (gradientField (pair X Y) reverseTest (fields H Y))
      (gradientField (pair X Y) reverseTest (fields G Y)) (fun _ _ => 0) := by
  have hp (i) := hy.pair_process hx i
  have hz : W.PairProcess (0 : Field d Ω) 0 (fun _ _ => 0) := by
    refine ⟨W.pair_zero.predictable.1,W.pair_zero.predictable.2,fun t => ?_⟩
    rw [show upTo t (0 : Field d Ω) = 0 by funext z; simp [upTo]]
    exact W.pair_zero
  have hd := reverseTest_smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have ha := fun i => (hp i).adapted
  refine hz.congr_fields (gradientField_predictable (fun i => (hp i).jumpField) ha hd)
    (gradientField_predictable (fun i => (hp i).gaussianField) ha hd) ?_
  filter_upwards [hx.cadlag hr,hy.cadlag] with ω hu hv
  exact fun _ hs x => ⟨MixedBasis.SolvesExponential.pair_zero hu hv H hs x,MixedBasis.SolvesExponential.pair_zero hu hv G hs x⟩

end GaussianWhite.SolvesPairExponential
end LevyIntegration.Noise
