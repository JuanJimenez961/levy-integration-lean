module

public import LevyIntegration.DaniellCalculus.Density

@[expose] public section

/-! # The continuous bracket from the variations of coordinates and pairwise sums -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {x a : ℝ → ℝ} {s t : ℝ} {k : ℕ → ℕ}

variable {ι : Type*} {V : ℝ → ι → ℝ}
    {A : ι → ℝ → ℝ} {R : ι → ι → ℝ → ℝ}

structure MatrixClocks (V : ℝ → ι → ℝ) (A : ι → ℝ → ℝ) (R : ι → ι → ℝ → ℝ) : Prop where
  cadlag : IsCadlag V
  single : ∀ i, SquareClock (fun s => V s i) (A i)
  pair : ∀ i j, SquareClock (fun s => V s i + V s j) (R i j)

namespace MatrixClocks

def measures (h : MatrixClocks V A R) : ι ⊕ (ι × ι) → Measure ℝ
  | .inl i => (h.single i).continuousMeasure
  | .inr (i,j) => (h.pair i j).continuousMeasure

instance (h : MatrixClocks V A R) (k : ι ⊕ (ι × ι)) :
    IsLocallyFiniteMeasure (h.measures k) := by
  rcases k with i|⟨i,j⟩ <;> simp only [measures] <;> infer_instance

instance (h : MatrixClocks V A R) (k : ι ⊕ (ι × ι)) :
    NullSingletonClass (h.measures k) := by
  rcases k with i|⟨i,j⟩ <;> simp only [measures] <;> infer_instance

variable [Fintype ι]

theorem jump_sum (h : MatrixClocks V A R) (i j : ι) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    HasSum (fun r : Ioc 0 T => (Ioc s t).indicator
      (fun _ => jumpValue T V (incrementProduct i j) r) r)
      ((R i j t - R i j s - (h.pair i j).continuousMeasure.real (Ioc s t) -
        (A i t - A i s - (h.single i).continuousMeasure.real (Ioc s t)) -
        (A j t - A j s - (h.single j).continuousMeasure.real (Ioc s t))) / 2) := by
  have hp := (h.pair i j).split hs hst ht
  have ha (u) := (h.single u).split hs hst ht
  refine (((hp.sub (ha i)).sub (ha j)).div_const 2).congr_fun ?_
  intro r
  have hl (u : ι) : Tendsto (fun v => V v u) (𝓝[<] (r:ℝ)) (𝓝 (leftLim V r u)) :=
    tendsto_pi_nhds.mp (h.cadlag.tendsto_nhdsLT_leftLim r) u
  simp only [indicator,jumpValue,incrementProduct,
    leftLim_eq_of_tendsto ((hl i).add (hl j)),leftLim_eq_of_tendsto (hl i),
    leftLim_eq_of_tendsto (hl j)]
  split <;> ring

def bracket (h : MatrixClocks V A R) : Bracket ι := Bracket.polarize h.measures

theorem polarized (h : MatrixClocks V A R) (T : ℝ) :
    PolarizedClock V (h.bracket.restrict T) A R := by
  intro i j s t hs hst ht
  unfold Bracket.restrict bracket
  simp only
  rw [Bracket.integral_polarize h.measures i j hs, (h.jump_sum i j hs hst ht).tsum_eq]
  simp only [measures]
  ring

end MatrixClocks

end LevyIntegration.Ito
