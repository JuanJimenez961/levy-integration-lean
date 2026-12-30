module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-! # Finite maxima and the deterministic inequalities for Doob's estimate -/

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.MaximalInequality

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} {S : Finset ℝ≥0} {s t : ℝ≥0} {p : ℝ}

theorem young (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p * (x * y ^ (p - 1)) ≤ x ^ p + (p-1) * y ^ p := by
  have hp' : 0 < p := by linarith
  have h := Real.HolderConjugate.conjExponent hp
  have he := h.sub_one_mul_conj
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.young_inequality_of_nonneg hx (Real.rpow_nonneg hy (p-1)) h) hp'.le
  rw [← Real.rpow_mul hy,he,mul_add,mul_div_cancel₀ _ hp'.ne',← mul_div_assoc,
    mul_comm p (y ^ p),mul_div_assoc,h.div_conj_eq_sub_one,mul_comm (y ^ p)] at h₁
  exact h₁

theorem peak_step (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y ^ p - y ^ p ≤ (p / (p-1)) * ((max x y ^ (p-1) - y ^ (p-1)) * x) := by
  rcases le_total x y with h|h
  · simp [max_eq_right h]
  rw [max_eq_left h,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hp)]
  have he : x ^ (p-1) * x = x ^ p := by
    have h := Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp.le) zero_le_one
    rw [sub_add_cancel,Real.rpow_one] at h
    exact h.symm
  rw [sub_mul _ _ x,he]
  linarith only [young hp hx hy]

/-- Maximum of absolute values at a finite set of observation times. -/
def peak (X : ℝ≥0 → Ω → ℝ) (S : Finset ℝ≥0) (ω : Ω) : ℝ :=
  NNReal.toReal (S.sup fun t => ‖X t ω‖₊)

omit m in
theorem peak_nonneg (X : ℝ≥0 → Ω → ℝ) (S : Finset ℝ≥0) (ω : Ω) :
    0 ≤ peak X S ω := NNReal.coe_nonneg _

omit m in
@[simp] theorem peak_empty (X : ℝ≥0 → Ω → ℝ) : peak X ∅ = 0 := by
  funext ω
  simp [peak]

omit m in
theorem peak_insert (X : ℝ≥0 → Ω → ℝ) (S : Finset ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    peak X (insert s S) ω = max |X s ω| (peak X S ω) := by
  simp [peak,Finset.sup_insert,Real.norm_eq_abs]

theorem peak_measurable (ha : Adapted ℱ X) (hs : ∀ r ∈ S, r ≤ t) :
    Measurable[ℱ t] (peak X S) := by
  induction S using Finset.induction_on with
  | empty => rw [peak_empty]; exact measurable_const
  | @insert u S _ ih =>
    have hu := (ha u).mono (ℱ.mono (hs u (Finset.mem_insert_self _ _))) le_rfl
    rw [show peak X (insert u S) = _ from funext (peak_insert X S u)]
    exact (continuous_abs.measurable.comp hu).max
      (ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)))

theorem peak_memLp (h : ∀ t, MemLp (X t) (ENNReal.ofReal p) P) (S : Finset ℝ≥0) :
    MemLp (peak X S) (ENNReal.ofReal p) P := by
  induction S using Finset.induction_on with
  | empty => rw [peak_empty]; exact MemLp.zero
  | @insert u S _ ih =>
    exact ((h u).abs.sup ih).ae_eq (ae_of_all _ fun ω => (peak_insert X S u ω).symm)

variable [IsFiniteMeasure P]

theorem abs_moment {U : Ω → ℝ} (hp : 1 < p) (hu : MemLp U (ENNReal.ofReal p) P) :
    Integrable (fun ω => |U ω| ^ p) P := by
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (zero_le_one.trans hp.le)]
    using hu.integrable_norm_rpow'

theorem peak_moment (hp : 1 < p) (h : ∀ t, MemLp (X t) (ENNReal.ofReal p) P) (S : Finset ℝ≥0) :
    Integrable (fun ω => peak X S ω ^ p) P := by
  simpa only [abs_of_nonneg (peak_nonneg X S _)] using abs_moment hp (peak_memLp h S)

theorem weighted_moment (hp : 1 < p) (h : ∀ t, MemLp (X t) (ENNReal.ofReal p) P)
    (S : Finset ℝ≥0) (t : ℝ≥0) :
    Integrable (fun ω => peak X S ω ^ (p-1) * |X t ω|) P := by
  have hp' : 0 < p := by linarith
  have hb := ((abs_moment hp (h t)).add ((peak_moment hp h S).const_mul (p-1))).div_const p
  apply hb.mono_nonneg
  · exact (((peak_memLp h S).aemeasurable.pow_const _).mul (h t).abs.aemeasurable).aestronglyMeasurable
  · exact ae_of_all _ fun ω => mul_nonneg (Real.rpow_nonneg (peak_nonneg _ _ _) _) (abs_nonneg _)
  filter_upwards with ω
  change _ ≤ (|X t ω| ^ p + (p-1) * peak X S ω ^ p) / p
  rw [le_div_iff₀ hp',mul_comm _ p,mul_comm _ |X t ω|]
  exact young hp (abs_nonneg _) (peak_nonneg _ _ _)

end LevyIntegration.MaximalInequality
