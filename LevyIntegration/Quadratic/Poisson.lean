module

public import LevyIntegration.Quadratic.Integration

@[expose] public section

/-! # Itô formula for jump and drift integrals without Gaussian data -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem IsIntegralProcess.add (hx : ξ.IsIntegralProcess H X) (hy : ξ.IsIntegralProcess G Y)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) : ξ.IsIntegralProcess (H+G) (X+Y) := by
  intro t
  rw [show upTo t (H+G) = upTo t H + upTo t G from by
    funext z
    simp only [upTo,indicator,Pi.add_apply]
    split <;> simp]
  exact (hx t).add (hy t) (hp.upTo t) (hg.upTo t)

theorem IsIntegralProcess.cadlag (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  obtain ⟨Y,hy,_,hc⟩ := hx.locally.exists_cadlag hp
  filter_upwards [hx.indistinguishable hy hr
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)] with ω hω
  simp only [hω]
  exact hc ω

theorem jumpVector_jumps [Countable ι] (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ i,
      vectorPath V ω s i - leftLim (vectorPath V ω) s i =
        sliceValue (ξ.N ω) (jump (F i) ω) s := by
  filter_upwards [ae_all_iff.mpr fun i => (hv i).jumps (hp i) (hr i)] with ω hω
  intro s hs i
  have hl : leftLim (vectorPath V ω) s = fun j =>
      V j s.toNNReal ω - sliceValue (ξ.N ω) (jump (F j) ω) s := by
    refine leftLim_eq_of_tendsto (tendsto_pi_nhds.mpr fun j => ?_)
    have h := (hω j s.toNNReal (Real.toNNReal_pos.mpr hs)).comp (toNNReal_left hs)
    rw [Real.coe_toNNReal _ hs.le] at h
    exact h
  rw [hl]
  exact sub_sub_cancel _ _

theorem jumpCross_interval [Fintype ι] (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) (i j : ι) :
    ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      HasSum (fun s : Ioc 0 T => (Ioc a b).indicator
        (fun _ => jumpValue T (vectorPath V ω) (incrementProduct i j) s) s)
        (ξ.jumpCross (F i) (F j) ω b - ξ.jumpCross (F i) (F j) ω a) := by
  have hab := ((hv i).add (hv j) (hp i) (hp j)).locally
  filter_upwards [jumpVector_jumps hp hv hr,
    jumpCross_hasSum (hp i) (hp j) (hv i).locally (hv j).locally hab hT] with ω he hs
  intro a b ha hab' hb
  apply ((hs b ⟨ha.trans hab',hb⟩).sub (hs a ⟨ha,hab'.trans hb⟩)).congr_fun
  intro s
  simp only [jumpValue,incrementProduct,he _ s.property.1,indicator,mem_Ioc]
  have hp := s.property.1
  split_ifs <;> grind

def zeroBracket (ι : Type*) (T : ℝ) : ContinuousBracket ι T :=
  ⟨volume,inferInstance,fun _ _ => 0,fun _ _ => integrableOn_zero⟩

variable [Fintype ι]

theorem rawCovariation (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) :
    RawCovariationInMeasure P (vectorPath V) (fun _ => zeroBracket ι T) := by
  refine rawCovariation_of_polarization
    (A := fun i => realPath (ξ.jumpSquare (F i)))
    (D := fun i j => realPath (ξ.jumpSquare (F i + F j))) hT
    (fun _ => Measurable.of_eval fun i => ((hv i).adapted (hp i)).measurable) ?_
    (fun i => (hv i).gridVariation (hp i) (hr i) hT) ?_ ?_
  · filter_upwards [ae_all_iff.mpr fun i => (hv i).cadlag (hp i) (hr i)] with ω hω
    exact vectorPath_cadlag hω
  · intro i j
    refine ((hv i).add (hv j) (hp i) (hp j)).gridVariation ((hp i).add (hp j)) ?_ hT
    filter_upwards [hr i,hr j] with ω hi hj
    exact fun t => (hi t).add (hj t)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [jumpCross_interval hp hv hr hT i j] with ω hj
  intro a b ha hab hb
  rw [(hj a b ha hab hb).tsum_eq]
  simp [zeroBracket,jumpCross]

theorem jump_ito [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) :
    ∃ I : Ω → ℝ,
      TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop I ∧
      ∀ᵐ ω ∂P, HasSum (fun s : Ioc 0 T => f (vectorPath V ω s) -
        f (leftLim (vectorPath V ω) s) -
        fderiv ℝ f (leftLim (vectorPath V ω) s) (vectorPath V ω s - leftLim (vectorPath V ω) s))
        (f (vectorPath V ω T) - f (vectorPath V ω 0) - I ω) := by
  let _ := ξ.isProbability
  simpa [ContinuousBracket.contract,ContinuousBracket.weighted,zeroBracket] using
    (rawCovariation hp hv hr hT).ito hf

end LevyIntegration.Noise
