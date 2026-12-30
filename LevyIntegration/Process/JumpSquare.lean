module

public import LevyIntegration.Process.Canonical
import all LevyIntegration.Approximants

@[expose] public section

/-! # Almost surely finite sums of squared transformed jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open ProbabilityTheory

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ}

private theorem square_bound {x : ℝ} {n : ℕ} (h : |x| ≤ n) :
    ‖x ^ 2‖ₑ ≤ ((n:ℝ≥0∞) + 1) ^ (2:ℝ) * (min 1 ‖x‖ₑ) ^ (2:ℝ) := by
  rw [eNorm_pow,← ENNReal.rpow_two,← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  have hn : ‖x‖ₑ ≤ n := by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h
  exact le_min (hn.trans le_self_add) (le_mul_of_one_le_left' le_add_self)

theorem Predictable.jump_square (hp : ξ.Predictable H) (ha : ξ.admissible H) :
    ∀ᵐ ω ∂P, Integrable (fun a => LevyIntegration.jump H ω a ^ 2) (ξ.N ω) := by
  have hs := sampled_finite_of_stop hp ha (hp.beforeLevel hp ha)
  filter_upwards [hs,counts_of_sampled hp.measurable hs,ξ.ae_null_of_lt_one] with ω he hc hg
  have hm := hp.jump.path ω
  obtain ⟨n,hn⟩ := bounded_of_finite_large_count hm hg (by simpa [LevyIntegration.jump] using hc 0)
  refine ⟨(hm.pow_const (2:ℕ)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def,lt_top_iff_ne_top]
  have hf : ((n:ℝ≥0∞) + 1) ^ (2:ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hf he) ?_
  rw [← lintegral_const_mul' _ _ hf]
  exact lintegral_mono_ae (hn.mono fun _ hx => square_bound hx)

/-- Sum of squares up to a deterministic time, including its right endpoint. -/
def jumpSquare (ξ : Noise d P) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) :=
  ∫ a, jump (upTo t H) ω a ^ 2 ∂ξ.N ω

theorem jumpSquare_eq (ξ : Noise d P) (H : Field d Ω) (ω : Ω) (t : ℝ≥0) :
    ξ.jumpSquare H t ω = rawPath (ξ.N ω) (fun a => jump H ω a ^ 2) t := by
  rw [jumpSquare,transform_upTo H t (fun x => x ^ 2) (by simp),
    integral_indicator (measurable_markTime measurableSet_Ioc)]
  rfl

theorem LocallyAdmissible.jumpSquare_aemeasurable (ha : ξ.LocallyAdmissible H)
    (hp : ξ.Predictable H) (t : ℝ≥0) : AEMeasurable (ξ.jumpSquare H t) P :=
  ((hp.upTo t).jump.realtest (f := fun x => x ^ 2) (by fun_prop)).sample_meas
    ((hp.upTo t).jump_square (ha t))

theorem jumpSquare_stopped (ξ : Noise d P) (H : Field d Ω) (τ : Ω → WithTop ℝ≥0) :
    ξ.jumpSquare (stopAt τ H) = stoppedProcess (ξ.jumpSquare H) τ := by
  funext t ω
  simp only [stoppedProcess,jumpSquare,jump,upTo_stopAt]

theorem retained_square {μ : Measure (Mark d)} {q : Mark d → ℝ} (hm : Measurable q)
    (hf : Integrable (fun a => q a ^ 2) μ) (j : ℕ) :
    Integrable (fun a => above j (q a) ^ 2) μ := by
  apply hf.norm.mono' (((measurable_above j).comp hm).pow_const (2:ℕ)).aestronglyMeasurable
  refine ae_of_all _ fun a => ?_
  change ‖above j (q a) ^ 2‖ ≤ ‖q a ^ 2‖
  unfold above
  split <;> simp [sq_nonneg]

end LevyIntegration.Noise
