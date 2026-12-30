module

public import LevyIntegration.Quadratic.Density
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import all LevyIntegration.Variance.Covariance

@[expose] public section

/-! # A grid-independent error bound for square-integrable martingales -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {ℱ : Filtration ℝ≥0 m} [IsFiniteMeasure P]

theorem martingale_increment_sq (hm : Martingale X ℱ P)
    (hx : ∀ t, MemLp (X t) 2 P) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, (X t ω - X s ω) ^ 2 ∂P) =
      (∫ ω, X t ω ^ 2 ∂P) - ∫ ω, X s ω ^ 2 ∂P := by
  have hi := (hx s).integrable_mul (hx t)
  have he : (∫ ω, (X s * X t) ω ∂P) = ∫ ω, X s ω ^ 2 ∂P := by
    rw [← integral_condExp (ℱ.le s)]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hm.stronglyAdapted s) hi
      (hm.integrable t),hm.condExp_ae_eq hst] with ω ha hb
    simp only [ha,Pi.mul_apply,hb,sq]
  have hid (ω) : (X t ω - X s ω) ^ 2 =
      X t ω ^ 2 - 2 * (X s * X t) ω + X s ω ^ 2 := by
    simp only [Pi.mul_apply]
    ring
  simp_rw [hid]
  have hi' : Integrable (fun ω => X t ω ^ 2 - 2 * (X s * X t) ω) P :=
    (hx t).integrable_sq.sub (hi.const_mul (2:ℝ))
  rw [integral_add hi' (hx s).integrable_sq,
    integral_sub (hx t).integrable_sq (hi.const_mul _),integral_const_mul,he]
  ring

theorem martingale_qsum (hT : 0 < T) (hm : Martingale X ℱ P)
    (hx : ∀ t, MemLp (X t) 2 P) (n : ℕ) :
    (∫ ω, qsum T (realPath X ω) n (n+1) ∂P) =
      (∫ ω, X T.toNNReal ω ^ 2 ∂P) - ∫ ω, X 0 ω ^ 2 ∂P := by
  let t := fun i => (itoNode T n i).toNNReal
  have hi (i) : Integrable (fun ω => delta T (realPath X ω) n i ^ 2) P :=
    ((hx (t (i+1))).sub (hx (t i))).integrable_sq
  unfold qsum
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hg (i) : (∫ ω, delta T (realPath X ω) n i ^ 2 ∂P) =
      (∫ ω, X (t (i+1)) ω ^ 2 ∂P) - ∫ ω, X (t i) ω ^ 2 ∂P :=
    martingale_increment_sq hm hx (Real.toNNReal_mono ((itoNode_mono hT n) i.lt_succ_self).le)
  simp_rw [hg]
  rw [Finset.sum_range_sub (fun i => ∫ ω, X (t i) ω ^ 2 ∂P)]
  simp [t]

theorem martingale_qsum_bound (hT : 0 < T) (hm : Martingale X ℱ P)
    (hx : ∀ t, MemLp (X t) 2 P) (n : ℕ) :
    eLpNorm (fun ω => qsum T (realPath X ω) n (n+1)) 1 P ≤
      eLpNorm (X T.toNNReal) 2 P ^ (2:ℝ) := by
  let Q := fun ω => qsum T (realPath X ω) n (n+1)
  have hi : Integrable Q P := by
    unfold Q qsum
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((hx (itoNode T n (i+1)).toNNReal).sub (hx (itoNode T n i).toNNReal)).integrable_sq
  have he : eLpNorm Q 1 P = ENNReal.ofReal (∫ ω, Q ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => qsum_nonneg _ _ _ _)]
    exact lintegral_congr fun ω => by
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (show 0 ≤ Q ω from qsum_nonneg _ _ _ _)]
  rw [he]
  have hb : (∫ ω, Q ω ∂P) ≤ ∫ ω, X T.toNNReal ω ^ 2 ∂P := by
    unfold Q
    rw [martingale_qsum hT hm hx]
    exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
  have hl := hx T.toNNReal
  rw [integral_square hl.aestronglyMeasurable.aemeasurable]
  have hq := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hl.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat,NNReal.coe_ofNat] at hq
  rw [← hq,ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hl.eLpNorm_lt_top.ne)]

/-- In particular, the grid size can vary with the martingale. -/
theorem qsum_small_martingale (hT : 0 < T) {U : ℕ → ℝ≥0 → Ω → ℝ}
    (hm : ∀ j, Martingale (U j) ℱ P) (hx : ∀ j t, MemLp (U j t) 2 P)
    (he : Tendsto (fun j => eLpNorm (U j T.toNNReal) 2 P) atTop (𝓝 0)) (k : ℕ → ℕ) :
    TendstoInMeasure P (fun j ω => qsum T (realPath (U j) ω) (k j) (k j+1))
      atTop (fun _ => 0) := by
  have hh := he.ennrpow_const (2:ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
    (fun j => ?_)
  simpa only [Pi.sub_def,sub_zero] using martingale_qsum_bound hT (hm j) (hx j) (k j)

end LevyIntegration.Noise
