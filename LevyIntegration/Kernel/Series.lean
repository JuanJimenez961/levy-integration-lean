module

public import LevyIntegration.Kernel.Extension
public import LevyIntegration.Quadratic.JumpSeries

@[expose] public section

/-! # Products of actual jumps and the polarized mark sums -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem mark_square (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      HasSum (fun s : Ioc 0 T => (Ioc 0 t).indicator
        (fun _ => sliceValue (ξ.N ω) (scaleMark H B.K ω) s ^ 2) s)
        (ξ.markVariation (scaleMark H B.K) ω t) := by
  let R := scaleMark H B.K
  have h := ((B.mark_pred.scaleMark hp).markUpTo T.toNNReal).sample_square (ha.marks hp _)
  filter_upwards [ξ.ae_simpleSample,h] with ω hs hi
  refine squareSlices hs _ ?_
  have he : (fun a => markUpTo T.toNNReal R ω a ^ 2) =
      (markTime ⁻¹' Ioc 0 T).indicator (fun a => R ω a ^ 2) := by
    funext a
    rw [markUpTo,Real.coe_toNNReal _ hT.le]
    simp only [indicator]
    split <;> simp
  rw [he,integrable_indicator_iff (measurable_markTime measurableSet_Ioc)] at hi
  exact hi

def jumpCross (B : ξ.KernelModel) (H G : Field d Ω) (ω : Ω) (t : ℝ) :=
  (ξ.markVariation (scaleMark (H+G) B.K) ω t - ξ.markVariation (scaleMark H B.K) ω t -
    ξ.markVariation (scaleMark G B.K) ω t) / 2

theorem jumpCross_hasSum (hx : B.IsProcess H X) (hy : B.IsProcess G Y) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, HasSum (fun s : Ioc 0 T => (Ioc 0 t).indicator (fun _ =>
      sliceValue (ξ.N ω) (scaleMark H B.K ω) s * sliceValue (ξ.N ω) (scaleMark G B.K ω) s) s)
      (B.jumpCross H G ω t) := by
  have hz := hx.add hy
  filter_upwards [ξ.ae_simpleSample,mark_square hx.locally hx.predictable hT,
    mark_square hy.locally hy.predictable hT,mark_square hz.locally hz.predictable hT]
    with ω hs h1 h2 h3
  intro t ht
  apply ((((h3 t ht).sub (h1 t ht)).sub (h2 t ht)).div_const 2).congr_fun
  intro s
  have he : scaleMark (H+G) B.K ω = scaleMark H B.K ω + scaleMark G B.K ω :=
    funext fun _ => add_mul _ _ _
  simp only [he,sliceValue_add_mark hs,indicator]
  split <;> ring

theorem vectorPath_jumps [Countable ι] (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i =
        sliceValue (ξ.N ω) (scaleMark (F i) B.K ω) s := by
  filter_upwards [ae_all_iff.mpr fun i => (hv i).jumps (hr i)] with ω hω
  intro s hs i
  have hl : leftLim (vectorPath V ω) s = fun j =>
      V j s.toNNReal ω - sliceValue (ξ.N ω) (scaleMark (F j) B.K ω) s := by
    refine leftLim_eq_of_tendsto (tendsto_pi_nhds.mpr fun j => ?_)
    have h := (hω j s.toNNReal (Real.toNNReal_pos.mpr hs)).comp (toNNReal_left hs)
    rw [Real.coe_toNNReal _ hs.le] at h
    exact h
  rw [hl]
  exact sub_sub_cancel _ _

theorem jumpCross_interval [Fintype ι] (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) (i j : ι) :
    ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      HasSum (fun s : Ioc 0 T => (Ioc a b).indicator
        (fun _ => jumpValue T (vectorPath V ω) (incrementProduct i j) s) s)
        (B.jumpCross (F i) (F j) ω b - B.jumpCross (F i) (F j) ω a) := by
  filter_upwards [vectorPath_jumps hv hr,jumpCross_hasSum (hv i) (hv j) hT] with ω he hs
  intro a b ha hab hb
  apply ((hs b ⟨ha.trans hab,hb⟩).sub (hs a ⟨ha,hab.trans hb⟩)).congr_fun
  intro s
  simp only [jumpValue,incrementProduct,he _ s.property.1,indicator,mem_Ioc]
  have hp := s.property.1
  split_ifs <;> grind

end KernelModel
end LevyIntegration.Noise
