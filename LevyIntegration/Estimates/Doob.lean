module

public import LevyIntegration.Estimates.Peak
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-! # Doob's Lᵖ maximal inequality for a finite set of times -/

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.MaximalInequality

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} {S : Finset ℝ≥0} {s t : ℝ≥0} {p : ℝ}
variable [IsFiniteMeasure P]

private theorem weighted_le (hm : Martingale X ℱ P) (hst : s ≤ t) {U : Ω → ℝ}
    (hu : Measurable[ℱ s] U) (h₀ : ∀ ω, 0 ≤ U ω) (hi : ∀ r, Integrable (U * |X r|) P) :
    (∫ ω, U ω * |X s ω| ∂P) ≤ ∫ ω, U ω * |X t ω| ∂P := by
  have h := condExp_mul_of_stronglyMeasurable_left hu.stronglyMeasurable (hi t) (hm.integrable t).abs
  change (∫ ω, (U * |X s|) ω ∂P) ≤ ∫ ω, (U * |X t|) ω ∂P
  rw [← integral_condExp (f := U * |X t|) (ℱ.le s)]
  apply integral_mono_ae (hi s) integrable_condExp
  filter_upwards [h,hm.condExp_ae_eq hst,
    abs_condExp_ae_le_condExp_abs (μ := P) (m := ℱ s) (X t)] with ω he hx hb
  rw [he,Pi.mul_apply,Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left (by simpa only [Pi.abs_apply,hx] using hb) (h₀ ω)

private theorem finite_bound (hp : 1 < p) (hm : Martingale X ℱ P)
    (h : ∀ r, MemLp (X r) (ENNReal.ofReal p) P) (hs : ∀ r ∈ S, r ≤ t) :
    (∫ ω, peak X S ω ^ p ∂P) ≤ p / (p-1) * ∫ ω, peak X S ω ^ (p-1) * |X t ω| ∂P := by
  have hp' : 0 < p := by linarith
  have hp₁ := sub_pos.mpr hp
  induction S using Finset.induction_on_max with
  | empty => simp [Real.zero_rpow hp'.ne',Real.zero_rpow hp₁.ne']
  | insert s S hs' ih =>
    have hst := hs s (Finset.mem_insert_self _ _)
    have ih' := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have ha := hm.stronglyAdapted.adapted
    have hi := weighted_moment hp h
    let U := fun ω => peak X (insert s S) ω ^ (p-1) - peak X S ω ^ (p-1)
    have hu : Measurable[ℱ s] U :=
      ((peak_measurable ha (S := insert s S) (fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl|hr
        · exact le_rfl
        exact (hs' _ hr).le)).pow_const _).sub
        ((peak_measurable ha (S := S) (fun r hr => (hs' r hr).le)).pow_const _)
    have h₀ (ω) : 0 ≤ U ω := by
      unfold U
      rw [sub_nonneg,peak_insert]
      exact Real.rpow_le_rpow (peak_nonneg _ _ _) (le_max_right _ _) hp₁.le
    have hU (r) : Integrable (U * |X r|) P := by
      simpa only [U,Pi.mul_def,Pi.abs_apply,Pi.sub_def,sub_mul]
        using (hi (insert s S) r).sub (hi S r)
    have hw := weighted_le hm hst hu h₀ hU
    simp only [U,sub_mul] at hw
    rw [integral_sub (hi _ _) (hi _ _),integral_sub (hi _ _) (hi _ _)] at hw
    have hstep : (∫ ω, peak X (insert s S) ω ^ p ∂P) - (∫ ω, peak X S ω ^ p ∂P) ≤
        p / (p-1) * ((∫ ω, peak X (insert s S) ω ^ (p-1) * |X s ω| ∂P) -
          ∫ ω, peak X S ω ^ (p-1) * |X s ω| ∂P) := by
      rw [← integral_sub (peak_moment hp h _) (peak_moment hp h _),
        ← integral_sub (hi _ _) (hi _ _),← integral_const_mul]
      apply integral_mono ((peak_moment hp h _).sub (peak_moment hp h _))
        (((hi _ _).sub (hi _ _)).const_mul _)
      intro ω
      simp only [Pi.sub_apply,peak_insert,← sub_mul]
      exact peak_step hp (abs_nonneg _) (peak_nonneg _ _ _)
    have he := hstep.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    linarith only [he,ih']

/-- Doob's inequality with constant (p / (p - 1))^p. The terminal time
need only bound the observation set. -/
theorem finite_doob (hp : 1 < p) (hm : Martingale X ℱ P)
    (h : ∀ r, MemLp (X r) (ENNReal.ofReal p) P) (hs : ∀ r ∈ S, r ≤ t) :
    (∫ ω, peak X S ω ^ p ∂P) ≤ (p/(p-1)) ^ p * ∫ ω, |X t ω| ^ p ∂P := by
  have hp' : 0 < p := by linarith
  have hp₁ := sub_pos.mpr hp
  let q := p / (p-1)
  have hq : 0 < q := div_pos hp' hp₁
  have h₁ := mul_le_mul_of_nonneg_left (finite_bound hp hm h hs) hp'.le
  have h₂ : p * (q * ∫ ω, peak X S ω ^ (p-1) * |X t ω| ∂P) ≤
      q ^ p * (∫ ω, |X t ω| ^ p ∂P) + (p-1) * ∫ ω, peak X S ω ^ p ∂P := by
    have ha := abs_moment hp (h t)
    have hb := peak_moment hp h S
    have hc := weighted_moment hp h S t
    rw [← mul_assoc,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (ha.const_mul _) (hb.const_mul _)]
    apply integral_mono (hc.const_mul _) ((ha.const_mul _).add (hb.const_mul _))
    intro ω
    have hy := young hp (mul_nonneg hq.le (abs_nonneg (X t ω))) (peak_nonneg X S ω)
    rw [Real.mul_rpow hq.le (abs_nonneg _)] at hy
    simp only [Pi.add_apply]
    linarith only [hy]
  change _ ≤ q ^ p * _
  linarith only [h₁.trans h₂]

theorem finite_doob_enn (hp : 1 < p) (hm : Martingale X ℱ P)
    (h : ∀ r, MemLp (X r) (ENNReal.ofReal p) P) (hs : ∀ r ∈ S, r ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (peak X S ω) ^ p ∂P) ≤
      ENNReal.ofReal ((p/(p-1)) ^ p) * ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  have hp₁ := sub_pos.mpr hp
  have hp' := zero_le_one.trans hp.le
  have he := ENNReal.ofReal_le_ofReal (finite_doob hp hm h hs)
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal (peak_moment hp h S)
      (ae_of_all _ fun ω => Real.rpow_nonneg (peak_nonneg X S ω) p),
    ofReal_integral_eq_lintegral_ofReal (abs_moment hp (h t))
      (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) p)] at he
  simp only [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (peak_nonneg _ _ _) hp',
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp']
  exact he

end LevyIntegration.MaximalInequality
