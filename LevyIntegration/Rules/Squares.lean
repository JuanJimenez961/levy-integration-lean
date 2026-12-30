module

public import LevyIntegration.Rules.Operator
import all LevyIntegration.Gaussian.CellSign

@[expose] public section

/-! # Square summability from the small-scalar limit of the Daniell mean -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

open GaussianWhite

/-- Average the signs of a finite family. The fields need not have
disjoint supports. An absolute bound on their sum suffices. -/
theorem OrderContinuousOnSimple.sign_bound (hd : D.OrderContinuousOnSimple)
    {n : ℕ} {S : Fin n → Field d Ω} {X : Fin n → Ω → ℝ}
    (hp : ∀ i, ξ.Predictable (S i)) (hx : ∀ i, D.Extension (S i) (X i))
    (hb : ∀ q, ∑ i, |S i q| ≤ |H q|) (r : ℝ) :
    (∫⁻ ω, min 1 (∑ i, ‖r * X i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ 100 * D.mean (r • H) := by
  refine sign_cap_bound (fun i ω => r * X i ω) fun s => ?_
  let c := fun i => if s i then r else -r
  have hp' := fun i => (hp i).smul (c i)
  have hi := extension_finset_sum hd Finset.univ hp' (fun i => (hx i).smul hd (hp i) (c i))
  have he : (∑ i, c i • X i) = (fun ω => ∑ i, if s i then r * X i ω else -(r * X i ω)) := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  rw [he] at hi
  refine ⟨aemeasurable_const.min hi.aemeasurable.eNorm,
    (hi.mean_bound hd (ξ.predictable_finset_sum _ hp')).trans (D.mean_mono fun q => ?_)⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc (i) : |c i| = |r| := by unfold c; split <;> simp
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,hc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hb q) (abs_nonneg r)

theorem OrderContinuousOnSimple.series_bound (hd : D.OrderContinuousOnSimple)
    (hp : ∀ n, ξ.Predictable (F n)) (hk : ∀ n, D.Extension (F n) (K n))
    (hb : ∀ n q, ∑ i ∈ Finset.range n, |F i q| ≤ |H q|) (r : ℝ) :
    (∫⁻ ω, min 1 (∑' i, ‖r * K i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ 100 * D.mean (r • H) := by
  let Y := fun n ω => min 1 (∑ i ∈ Finset.range n, ‖r * K i ω‖ₑ ^ (2:ℕ))
  have hm n : AEMeasurable (Y n) P := aemeasurable_const.min
    (Finset.aemeasurable_fun_sum _ fun i _ =>
      (aemeasurable_const.mul (hk i).aemeasurable).eNorm.pow_const _)
  have ht (ω) : Tendsto (fun n => Y n ω) atTop
      (𝓝 (min 1 (∑' i, ‖r * K i ω‖ₑ ^ (2:ℕ)))) :=
    tendsto_const_nhds.min (ENNReal.tendsto_nat_tsum _)
  refine le_trans (lintegral_mono fun ω => (ht ω).liminf_eq.ge)
    ((lintegral_liminf_le' hm).trans (liminf_le_of_frequently_le
      (Eventually.of_forall fun n => ?_).frequently))
  have hu : ∀ q, ∑ i : Fin n, |F i q| ≤ |H q| := fun q => by
    rw [Fin.sum_univ_eq_sum_range (fun i => |F i q|)]
    exact hb n q
  simpa only [Y,← Fin.sum_univ_eq_sum_range] using
    hd.sign_bound (n := n) (fun i => hp i) (fun i => hk i) hu r

/-- If the mean of scalar multiples tends to zero, integrals of
absolutely dominated series have almost surely square-summable values. -/
theorem OrderContinuousOnSimple.square_summable (hd : D.OrderContinuousOnSimple)
    (hp : ∀ n, ξ.Predictable (F n)) (hk : ∀ n, D.Extension (F n) (K n))
    (hb : ∀ n q, ∑ i ∈ Finset.range n, |F i q| ≤ |H q|)
    (ht : Tendsto (fun r : ℝ => D.mean (r • H)) (𝓝 0) (𝓝 0)) :
    ∀ᵐ ω ∂P, (∑' i, ‖K i ω‖ₑ ^ (2:ℕ)) ≠ ∞ := by
  have hh := ENNReal.Tendsto.const_mul (a := 100)
    (ht.comp tendsto_one_div_add_atTop_nhds_zero_nat) (.inr (by norm_num))
  rw [mul_zero] at hh
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hh fun n => ?_)
  let r := 1 / ((n:ℝ)+1)
  have hr : r ≠ 0 := by unfold r; positivity
  let V := fun ω => min 1 (∑' i, ‖r * K i ω‖ₑ ^ (2:ℕ))
  have hm : AEMeasurable V P := aemeasurable_const.min (AEMeasurable.tsum fun i =>
    (aemeasurable_const.mul (hk i).aemeasurable).eNorm.pow_const _)
  have hu := meas_ge_le_lintegral_div hm (ε := 1) one_ne_zero ENNReal.one_ne_top
  rw [div_one] at hu
  refine le_trans (measure_mono ?_) (hu.trans (hd.series_bound hp hk hb r))
  intro ω hω
  have he : (∑' i, ‖K i ω‖ₑ ^ (2:ℕ)) = ∞ := not_not.mp hω
  change (1:ℝ≥0∞) ≤ V ω
  simp only [V,eNorm_mul,mul_pow,ENNReal.tsum_mul_left,he,
    ENNReal.mul_top (pow_ne_zero 2 (eNorm_ne_zero.mpr hr)),min_eq_left le_top,le_refl]

theorem OrderContinuousOnSimple.series_limit (hd : D.OrderContinuousOnSimple)
    (hp : ∀ n, ξ.Predictable (F n)) (hk : ∀ n, D.Extension (F n) (K n))
    (hb : ∀ n q, ∑ i ∈ Finset.range n, |F i q| ≤ |H q|)
    (ht : Tendsto (fun r : ℝ => D.mean (r • H)) (𝓝 0) (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, min 1 ‖K n ω‖ₑ ∂P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  suffices h : Tendsto (fun n => ∫⁻ ω, min 1 ‖K n ω‖ₑ ∂P) atTop
      (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) by simpa using h
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun n => aemeasurable_const.min (hk n).aemeasurable.eNorm)
    (fun n => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
  filter_upwards [hd.square_summable hp hk hb ht] with ω hω
  have hu : Tendsto (fun i => K i ω) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [ENNReal.toReal_pow,toReal_eNorm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (ENNReal.summable_toReal hω).tendsto_atTop_zero.sqrt
  simpa using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hu.eNorm

end SimpleRule
end LevyIntegration.Noise
