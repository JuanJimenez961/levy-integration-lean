module

public import LevyIntegration.Quadratic.Paths

@[expose] public section

/-! # Vector paths and their left limits -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

def vectorPath (V : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) (i : ι) :=
  V i t.toNNReal ω

theorem toNNReal_left {s : ℝ} (hs : 0 < s) :
    Tendsto Real.toNNReal (𝓝[<] s) (𝓝[<] s.toNNReal) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
    mem_of_superset self_mem_nhdsWithin fun _ h => (Real.toNNReal_lt_toNNReal_iff hs).mpr h⟩

omit m in
theorem vectorPath_cadlag {ω : Ω} (hv : ∀ i, IsCadlag (fun s => V i s ω)) :
    IsCadlag (vectorPath V ω) := by
  constructor
  · intro t
    refine continuousWithinAt_pi.mpr fun i => ?_
    exact ((isRightContinuous_iff_continuousWithinAt_Ici.mp
      (hv i).isRightContinuous) t.toNNReal).comp
        (f := Real.toNNReal) continuous_real_toNNReal.continuousWithinAt
        (fun _ h => Real.toNNReal_mono (le_of_lt h))
  · intro t
    rcases le_or_gt t 0 with ht|ht
    · refine ⟨fun i => V i 0 ω,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      funext i
      change V i 0 ω = V i s.toNNReal ω
      rw [Real.toNNReal_of_nonpos ((show s < t from hs).le.trans ht)]
    · exact ⟨fun i => leftLim (fun s => V i s ω) t.toNNReal,tendsto_pi_nhds.mpr
        (fun i => ((hv i).tendsto_nhdsLT_leftLim _).comp (toNNReal_left ht))⟩

omit m in
theorem vectorPath_leftLim {ω : Ω} (hv : ∀ i, IsCadlag (fun s => V i s ω))
    {t : ℝ} (ht : 0 < t) :
    leftLim (vectorPath V ω) t = fun i => leftLim (fun s => V i s ω) t.toNNReal :=
  leftLim_eq_of_tendsto (tendsto_pi_nhds.mpr
    (fun i => ((hv i).tendsto_nhdsLT_leftLim _).comp (toNNReal_left ht)))

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem vectorPath_measurable (hv : ∀ i, B.IsProcess (F i) (V i)) (t : ℝ) :
    Measurable (fun ω => vectorPath V ω t) :=
  Measurable.of_eval (fun i => (hv i).adapted.measurable)

theorem vectorPath_jumps [Countable ι] (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i =
        sliceValue (ξ.N ω) (jump (F i) ω) s := by
  filter_upwards [ae_all_iff.mpr fun i => (hv i).jumps (hr i)] with ω hω
  intro s hs i
  have hl : leftLim (vectorPath V ω) s = fun j =>
      V j s.toNNReal ω - sliceValue (ξ.N ω) (jump (F j) ω) s := by
    refine leftLim_eq_of_tendsto (tendsto_pi_nhds.mpr fun j => ?_)
    have h := (hω j s.toNNReal (Real.toNNReal_pos.mpr hs)).comp (toNNReal_left hs)
    rw [Real.coe_toNNReal _ hs.le] at h
    exact h
  rw [hl]
  exact sub_sub_cancel _ _

end MixedBasis
end LevyIntegration.Noise
