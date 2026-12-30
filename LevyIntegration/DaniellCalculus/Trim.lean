module

public import LevyIntegration.DaniellCalculus.Tagged
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Recovering the continuous entries as iterated grid limits -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {ι : Type*} [Fintype ι] {V : ℝ → ι → ℝ} {k : ℕ → ℕ}
    {C : ContinuousBracket ι T} {a b : ℝ}

open Exponential

def trim (q : ℕ) (x y : ι → ℝ) := cut q ‖y - x‖

def largeProduct (q : ℕ) (i j : ι) (x y : ι → ℝ) :=
  trim q x y * incrementProduct i j x y

def smallProduct (q : ℕ) (i j : ι) (x y : ι → ℝ) :=
  (1 - trim q x y) * incrementProduct i j x y

theorem largeProduct_limit (hx : IsCadlag V) (hT : 0 < T) (a b : ℝ) (q : ℕ) (i j : ι) :
    Tendsto (taggedGrid T V a b (largeProduct q i j)) atTop
      (𝓝 (∑' s, taggedJump T V a b (largeProduct q i j) s)) := by
  apply taggedGrid_limit hx hT a b (δ := 1 / ((q:ℝ)+1)) _ (by positivity)
  · intro x y h
    rw [lt_div_iff₀ (by positivity),mul_comm] at h
    simp [largeProduct,trim,cut,max_eq_left (sub_nonpos.mpr h.le)]
  unfold uncurry largeProduct trim cut incrementProduct
  fun_prop

theorem trim_eventually {x y : ι → ℝ} (h : x ≠ y) :
    ∀ᶠ q in atTop, trim q x y = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ‖y - x‖)
  rw [div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))] at hN
  filter_upwards [eventually_ge_atTop N] with j hj
  have he : 1 ≤ ((j:ℝ)+1) * ‖y-x‖ - 1 := by
    have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (N:ℝ) ≤ j)
      (norm_nonneg (y-x))
    linarith [norm_nonneg (y-x)]
  rw [trim,cut,norm_norm,min_eq_left (he.trans (le_max_right 0 _))]

theorem HasRawCovariationAlong.trim_limit (h : HasRawCovariationAlong V C k) (hk : StrictMono k)
    (a b : ℝ) (i j : ι) :
    Tendsto (fun q => ∑' s, taggedJump T V a b (largeProduct q i j) s) atTop
      (𝓝 (∑' s, taggedJump T V a b (incrementProduct i j) s)) := by
  have hs := h.bounded_energy.summable_product hk h.positive h.cadlag i j
    (continuous_const (y := (1:ℝ)))
  have hh : Summable (jumpValue T V (incrementProduct i j)) := by
    exact hs.congr fun _ => by simp only [jumpValue,coordinateProduct,incrementProduct,one_mul]
  refine tendsto_tsum_of_dominated_convergence hh.norm ?_ ?_
  · intro s
    apply tendsto_const_nhds.congr'
    by_cases he : leftLim V s = V s
    · simp [taggedJump,jumpValue,largeProduct,incrementProduct,he]
    filter_upwards [trim_eventually he] with q hq
    simp only [taggedJump,jumpValue,largeProduct,hq,one_mul]
  refine Eventually.of_forall fun q s => ?_
  unfold taggedJump
  by_cases hs : (s:ℝ) ∈ Ioc a b
  · rw [indicator_of_mem hs,jumpValue,largeProduct,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_of_nonneg (by unfold trim cut; positivity)]
    exact min_le_left _ _
  rw [indicator_of_notMem hs,norm_zero]
  exact norm_nonneg _

def trimmedEntry (C : ContinuousBracket ι T) (V : ℝ → ι → ℝ) (a b : ℝ) (q : ℕ) (i j : ι) :=
  C.entry i j b - C.entry i j a + (∑' s, taggedJump T V a b (incrementProduct i j) s) -
    ∑' s, taggedJump T V a b (largeProduct q i j) s

theorem HasRawCovariationAlong.small_limit (h : HasRawCovariationAlong V C k) (hk : StrictMono k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (q : ℕ) (i j : ι) :
    Tendsto (taggedGrid T V a b (smallProduct q i j) ∘ k) atTop
      (𝓝 (trimmedEntry C V a b q i j)) := by
  have h₁ := h.intervals i j a b ha hab hb
  rw [ContinuousBracket.interval _ _ _ ha hab hb] at h₁
  refine (h₁.sub ((largeProduct_limit h.cadlag h.positive a b q i j).comp
    hk.tendsto_atTop)).congr fun n => ?_
  simp only [comp_apply,taggedGrid,taggedSum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [cellValue,largeProduct,smallProduct]
  ring

theorem HasRawCovariationAlong.entry_limit (h : HasRawCovariationAlong V C k) (hk : StrictMono k)
    (a b : ℝ) (i j : ι) :
    Tendsto (fun q => trimmedEntry C V a b q i j) atTop
      (𝓝 (C.entry i j b - C.entry i j a)) := by
  have h' := (h.trim_limit hk a b i j).const_sub
    (C.entry i j b - C.entry i j a + ∑' s, taggedJump T V a b (incrementProduct i j) s)
  rw [add_sub_cancel_right] at h'
  exact h'

end LevyIntegration.Ito
