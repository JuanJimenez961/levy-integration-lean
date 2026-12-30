module

public import LevyIntegration.DaniellCalculus.Bracket
import all LevyIntegration.StochasticExponential.Adapted
import all LevyIntegration.Ito.Grid

@[expose] public section

/-! # Adaptedness and predictability of the continuous covariation process -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] {B : Ω → Ito.Bracket ι}

private theorem measurable_taggedGrid {U : Ω → ℝ → ι → ℝ}
    {g : (ι → ℝ) → (ι → ℝ) → ℝ} (hc : Continuous (uncurry g)) (n : ℕ)
    (h : ∀ r ≤ n+1, Measurable (fun ω => U ω (itoNode T n r))) :
    Measurable (fun ω => taggedGrid T (U ω) 0 T g n) := by
  unfold taggedGrid taggedSum
  refine Finset.measurable_fun_sum _ fun r hr => ?_
  have he := Finset.mem_range.mp hr
  exact measurable_const.mul (hc.measurable.comp ((h r he.le).prodMk (h (r+1) he)))

/-- Only the cumulative entries need to be measured in the sample.
The choice of Radon–Nikodym representatives is immaterial. -/
theorem matrixBracket_adapted (ha : ∀ i, Adapted ξ.F (V i))
    (hb : Ito.Bracket.Represents B P (vectorPath V)) (i j : ι) :
    Adapted ξ.F (Ito.Bracket.process B i j) := by
  intro t
  rcases t.coe_nonneg.eq_or_lt with ht|ht
  · change Measurable[ξ.F t] (fun ω => (B ω).entry i j t)
    simp only [← ht,Ito.Bracket.entry_zero]
    exact measurable_const
  obtain ⟨k,hk,hl⟩ := (hb t ht).extract strictMono_id
  refine measurable_limit (f := fun q ω =>
    trimmedEntry ((B ω).restrict t) (vectorPath V ω) 0 t q i j) ?_ ?_
  · intro q
    apply measurable_limit (f := fun n ω =>
      taggedGrid t (vectorPath V ω) 0 t (smallProduct q i j) (k n))
    · intro n
      have hc : Continuous (uncurry (smallProduct q i j)) := by
        unfold uncurry smallProduct trim Exponential.cut incrementProduct
        fun_prop
      apply measurable_taggedGrid (m := ξ.F t) hc
      intro r hr
      have hl := Real.toNNReal_mono (itoNode_mem ht hr).2
      rw [Real.toNNReal_coe] at hl
      have hv (l : ι) : Measurable[ξ.F t] (V l (itoNode t (k n) r).toNNReal) :=
        (ha l _).mono (ξ.F.mono hl) le_rfl
      let : MeasurableSpace Ω := ξ.F t
      exact Measurable.of_eval hv
    filter_upwards [hl] with ω hw
    exact hw.small_limit (strictMono_id.comp hk) le_rfl ht.le le_rfl q i j
  filter_upwards [hl] with ω hw
  have h := hw.entry_limit (strictMono_id.comp hk) 0 t i j
  rw [show ((B ω).restrict t).entry i j 0 = 0 from (B ω).entry_zero i j,sub_zero] at h
  exact h

theorem matrixBracket_predictable (ha : ∀ i, Adapted ξ.F (V i))
    (hb : Ito.Bracket.Represents B P (vectorPath V)) (i j : ι) :
    Measurable[ξ.F.predictable] (uncurry (Ito.Bracket.process B i j)) := by
  have he : leftEval (Ito.Bracket.process B i j) = Ito.Bracket.process B i j := by
    funext t ω
    rcases t.coe_nonneg.eq_or_lt with ht|ht
    · have h0 : t = 0 := NNReal.coe_eq_zero.mp ht.symm
      simp [h0,leftEval,Ito.Bracket.process]
    exact leftEval_eq_of_tendsto ht (Ito.Bracket.continuous B i j ω).continuousWithinAt.tendsto
  rw [← he]
  exact leftEval_predictable (matrixBracket_adapted ha hb i j)

end LevyIntegration.Noise
