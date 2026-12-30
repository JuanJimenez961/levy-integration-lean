module

public import LevyIntegration.StochasticExponential.Truncation
public import LevyIntegration.Calculus.Mixed
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # Adaptedness of the signed product and square summability of actual jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

omit m in
theorem realPath_cadlag {ω : Ω} (hc : IsCadlag (fun t => X t ω)) :
    IsCadlag (realPath X ω) :=
  (vectorPath_cadlag (V := fun _ : Unit => X) (ω := ω) (fun _ => hc)).continuous_comp
    (continuous_apply ())

omit m in
theorem realPath_left {ω : Ω} (hc : IsCadlag (fun t => X t ω)) {s : ℝ} (hs : 0 < s) :
    leftLim (realPath X ω) s = leftLim (fun t => X t ω) s.toNNReal :=
  leftLim_eq_of_tendsto ((hc.tendsto_nhdsLT_leftLim _).comp (toNNReal_left hs))

omit m in
theorem cadlag_of_realPath {ω : Ω} (hc : IsCadlag (realPath X ω)) :
    IsCadlag (fun t => X t ω) := by
  constructor
  · intro t
    have h := (hc.isRightContinuous t).comp (f := fun u : ℝ≥0 => (u:ℝ))
      NNReal.continuous_coe.continuousWithinAt (s := Ioi t) (fun _ h => h)
    simpa only [comp_def,realPath,Real.toNNReal_coe] using h
  · intro t
    have h : Tendsto (fun u : ℝ≥0 => (u:ℝ)) (𝓝[<] t) (𝓝[<] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,self_mem_nhdsWithin⟩
    refine ⟨leftLim (realPath X ω) t,?_⟩
    simpa only [comp_def,realPath,Real.toNNReal_coe] using (hc.tendsto_nhdsLT_leftLim t).comp h

def jumpProduct (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  product (factors (realPath X ω)) t

omit m in
theorem realPath_jumpProduct (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    realPath (jumpProduct X) ω = product (factors (realPath X ω)) := by
  funext t
  rw [realPath,jumpProduct]
  rcases le_total 0 t with ht|ht
  · rw [Real.coe_toNNReal _ ht]
  simp [Real.toNNReal_of_nonpos ht,product,Ioc_eq_empty_of_le ht]

private theorem measurable_limit {t : ℝ≥0} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, Measurable[ξ.F t] (f n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Measurable[ξ.F t] g := by
  let _ := ξ.complete
  have h : Measurable[ξ.F t] (fun ω => liminf (fun n => f n ω) atTop) := by
    let : MeasurableSpace Ω := ξ.F t
    exact Measurable.liminf hm
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (h hS) (μ := P)
  apply EventuallyEq.preimage
  filter_upwards [ht] with ω hω using hω.liminf_eq.symm

theorem jumpProduct_adapted (ha : Adapted ξ.F X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, SquareJumps (realPath X ω)) :
    Adapted ξ.F (jumpProduct X) := by
  intro t
  rcases eq_or_lt_of_le (show 0 ≤ (t:ℝ) from t.property) with ht|ht
  · unfold jumpProduct
    simp only [← ht,product_zero]
    exact measurable_const
  refine measurable_limit (f := fun j ω => ∏' s : Ioc (0:ℝ) (t:ℝ),
    cutFactor j (pathDelta (realPath X ω) s)) ?_ ?_
  · intro j
    refine measurable_limit (f := fun n ω => gridProduct t (realPath X ω) (cutFactor j) n) ?_ ?_
    · intro n
      have h (i) (hi : i ≤ n+1) :
          Measurable[ξ.F t] (fun ω => realPath X ω (itoNode t n i)) := by
        have he := Real.toNNReal_mono (itoNode_mem ht hi).2
        rw [Real.toNNReal_coe] at he
        exact (ha _).mono (ξ.F.mono he) le_rfl
      let : MeasurableSpace Ω := ξ.F t
      apply Finset.measurable_prod
      intro i hi
      have hie := Finset.mem_range.mp hi
      exact (continuous_cutFactor j).measurable.comp ((h _ hie).sub (h _ hie.le))
    filter_upwards [hc] with ω hω using cutFactor_limit (realPath_cadlag hω) ht j
  filter_upwards [hs] with ω hω using uncut_limit hω ht

theorem squareJumps_of_slices (hp : ξ.Predictable H) (hl : ξ.LocallyAdmissible H)
    (hj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t))) :
    ∀ᵐ ω ∂P, SquareJumps (realPath X ω) := by
  filter_upwards [hj,ae_all_iff.mpr fun n : ℕ =>
    jumpSquare_hasSum hp hl (show (0:ℝ) < n+1 by positivity)] with ω hj hw
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hn' : t ≤ (n:ℝ)+1 := by linarith
  have hh := (hw n t ⟨ht.le,hn'⟩).summable
  let j : Ioc 0 t → Ioc 0 ((n:ℝ)+1) := fun s => ⟨s,Ioc_subset_Ioc le_rfl hn' s.property⟩
  have hi : Injective j := fun _ _ he => Subtype.ext (congrArg (fun s : Ioc 0 ((n:ℝ)+1) => s.val) he)
  apply (hh.comp_injective hi).congr
  intro s
  have h := (hj s.val.toNNReal (Real.toNNReal_pos.mpr s.property.1)).comp
    (toNNReal_left s.property.1)
  rw [Real.coe_toNNReal _ s.property.1.le] at h
  have he : leftLim (realPath X ω) s = _ := leftLim_eq_of_tendsto h
  simp only [comp_apply,j,indicator_of_mem s.property,pathDelta,he,realPath,sub_sub_cancel]

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem IsProcess.squareJumps (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, SquareJumps (realPath X ω) :=
  squareJumps_of_slices hx.predictable ((B.locally_iff hx.predictable).mp hx.locally).1 (hx.jumps hr)

end MixedBasis
end LevyIntegration.Noise
