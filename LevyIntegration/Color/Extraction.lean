module

public import LevyIntegration.Color.Variation
import all LevyIntegration.Process.Uniform

@[expose] public section

/-!
# Completeness of predictable fields in probability for the spatial L² norm

Use two Borel–Cantelli estimates, first in probability, then in the
space-time measure for each good sample. Neither a spatial cutoff nor a
bound on expected energy is required.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {F : ℕ → Field d Ω}

private def ratio (n : ℕ) : ℝ≥0∞ := (2⁻¹:ℝ≥0∞)^n

private theorem geometric_eventually {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : ℕ → A → ℝ≥0∞} {u : ℕ → ℝ≥0∞} (hm : ∀ n, Measurable (f n))
    (hu : ∀ n, u n ≠ 0) (hf : ∀ n, u n ≠ ∞)
    (hb : ∀ᶠ n in atTop, (∫⁻ x, f n x ∂μ) ≤ u n * ratio n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x < u n := by
  let B := fun n => {x | u n ≤ f n x ∧ (∫⁻ y, f n y ∂μ) ≤ u n * ratio n}
  have hB (n) : μ (B n) ≤ ratio n := by
    by_cases h : (∫⁻ y, f n y ∂μ) ≤ u n * ratio n
    · refine (ENNReal.mul_le_mul_iff_right (hu n) (hf n)).mp ?_
      refine (mul_le_mul' le_rfl (measure_mono ?_)).trans
        ((mul_meas_ge_le_lintegral (hm n) (u n)).trans h)
      exact fun _ hx => hx.1
    · simp [B,h]
  have hs : (∑' n, μ (B n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by unfold ratio; rw [ENNReal.tsum_geometric_two]; norm_num)
      (tsum_le_tsum hB)
  filter_upwards [ae_eventually_notMem hs] with x hx
  filter_upwards [hx,hb] with n hn hn'
  exact lt_of_not_ge fun h => hn ⟨h,hn'⟩

private def threshold (n : ℕ) : ℝ≥0∞ := (ratio n)^2 * ratio n

private theorem ratio_pos (n : ℕ) : 0 < ratio n :=
  Ne.bot_lt (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num)))

private theorem ratio_le (n : ℕ) : ratio n ≤ 1 :=
  pow_le_one₀ bot_le (by norm_num : (2⁻¹:ℝ≥0∞) ≤ 1)

private theorem threshold_pos (n : ℕ) : 0 < threshold n :=
  Ne.bot_lt (mul_ne_zero (pow_ne_zero _ (ratio_pos n).ne') (ratio_pos n).ne')

private theorem threshold_le (n : ℕ) : threshold n ≤ 1 :=
  (mul_le_mul' (pow_le_one₀ bot_le (ratio_le n)) (ratio_le n)).trans_eq (one_mul _)

private theorem pointwise_of_geometric (hf : ∀ n, ξ.Predictable (F n))
    (hb : ∀ n, capEnergy (F n - F (n+1)) P ≤ threshold n * ratio n) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, Tendsto (fun n => F n (y,ω)) atTop
      (𝓝 (limsup (fun n => F n (y,ω)) atTop)) := by
  let U := fun n => F n - F (n+1)
  have hp n : ξ.Predictable (U n) := (hf n).sub (hf _)
  have hm n : Measurable (fun ω => min 1 (pathEnergy (U n) ω)) :=
    measurable_const.min (measurable_pathEnergy (hp n))
  have h := geometric_eventually hm (fun n => (threshold_pos n).ne')
    (fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (threshold_le n)) (Eventually.of_forall hb)
  filter_upwards [h] with ω hω
  have hw n : Measurable (fun y => energyDensity (U n) (y,ω)) :=
    ((hp n).measurable.comp measurable_prodMk_right).eNorm.pow_const _
  have hl : ∀ᶠ n in atTop, pathEnergy (U n) ω ≤ (ratio n)^2 * ratio n := by
    filter_upwards [hω] with n hn
    exact ((min_lt_iff.mp hn).resolve_left (not_lt.mpr (threshold_le n))).le
  have hy := geometric_eventually hw (fun n => pow_ne_zero 2 (ratio_pos n).ne')
    (fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ bot_le (ratio_le n))) hl
  filter_upwards [hy] with y h'
  have ht : Tendsto (fun n => F n (y,ω)) atTop (𝓝 (limUnder atTop (fun n => F n (y,ω)))) := by
    refine (uniform_geometric_tail (fun i (_ : Unit) => F i (y,ω))
      (S := univ) ?_).tendsto_at (mem_univ ())
    filter_upwards [h'] with n hn
    intro _ _
    change ‖F n (y,ω) - F (n+1) (y,ω)‖ₑ ^ (2:ℝ) < ratio n ^ 2 at hn
    rw [ENNReal.rpow_two] at hn
    have hg : ‖F n (y,ω) - F (n+1) (y,ω)‖ₑ ≤ ratio n :=
      le_of_not_gt (fun hg => hn.not_ge (pow_le_pow_left₀ bot_le hg.le _))
    rw [Real.eNorm_eq_ofReal_abs] at hg
    have hh := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ratio_le n)) hg
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ratio,ENNReal.toReal_pow,ENNReal.toReal_inv,
      ENNReal.toReal_ofNat,one_div] using hh
  rw [ht.limsup_eq]
  exact ht

theorem pointwise_subsequence (hf : ∀ n, ξ.Predictable (F n))
    (hc : Tendsto (fun ij : ℕ × ℕ => capEnergy (F ij.1 - F ij.2) P) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (G : Field d Ω), StrictMono φ ∧ ξ.Predictable G ∧
      ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, Tendsto (fun n => F (φ n) (y,ω)) atTop (𝓝 (G (y,ω))) := by
  have hb (n : ℕ) : ∃ N, ∀ i j : ℕ, N ≤ i → N ≤ j →
      capEnergy (F i - F j) P ≤ threshold n * ratio n := by
    have ht : 0 < threshold n * ratio n :=
      Ne.bot_lt (mul_ne_zero (threshold_pos n).ne' (ratio_pos n).ne')
    obtain ⟨⟨k,l⟩,h⟩ := eventually_atTop.mp (hc.eventually_le_const ht)
    exact ⟨max k l,fun i j hi hj => h (i,j)
      ⟨(le_max_left _ _).trans hi,(le_max_right _ _).trans hj⟩⟩
  choose N hn using hb
  obtain ⟨φ,hφ,hN⟩ := strict_dominating N
  let G : Field d Ω := fun z => limsup (fun n => F (φ n) z) atTop
  have hp : ξ.Predictable G :=
    ⟨Measurable.limsup (fun n => (hf (φ n)).measurable),
      Measurable.limsup (fun n => (hf (φ n)).predictable)⟩
  exact ⟨φ,G,hφ,hp,pointwise_of_geometric (fun n => hf (φ n))
    (fun n => hn n _ _ (hN n) ((hN n).trans (hφ.monotone n.le_succ)))⟩

end GaussianWhite
end LevyIntegration.Noise
