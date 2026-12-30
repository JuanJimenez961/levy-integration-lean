module

public import LevyIntegration.Color.Rule

@[expose] public section

/-!
# Necessity of the absolute energy test for nonnegative coloring kernels

Fatou is applied separately in the original space, the transformed space-time
and the probability space. No integrability of the limiting field is assumed.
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

theorem absoluteColor_fatou (hk : Measurable κ) (hf : ∀ n, Measurable (F n))
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) (z) :
    absoluteColor κ H z ≤ liminf (fun n => absoluteColor κ (F n) z) atTop := by
  have hm (n) : Measurable (fun x => ‖F n ((z.1.1,x),z.2)‖ₑ * ‖κ (z.1.2 - x)‖ₑ) :=
    ((hf n).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).eNorm.mul
      (hk.comp (measurable_const.sub measurable_id)).eNorm
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_liminf_le hm)
  exact (ENNReal.Tendsto.mul_const (b := ‖κ (z.1.2 - x)‖ₑ)
    (ht ((z.1.1,x),z.2)).eNorm (.inr eNorm_ne_top)).liminf_eq.ge

theorem absoluteEnergy_fatou (hk : Measurable κ) (hf : ∀ n, Measurable (F n))
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) (ω) :
    absoluteEnergy κ H ω ≤ liminf (fun n => absoluteEnergy κ (F n) ω) atTop := by
  have hm (n) : Measurable (fun y => absoluteColor κ (F n) (y,ω) ^ (2:ℝ)) :=
    ((measurable_absoluteColor hk (hf n)).comp measurable_prodMk_right).pow_const _
  have hsq : Monotone (fun x : ℝ≥0∞ => x ^ (2:ℝ)) :=
    fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  refine le_trans (lintegral_mono fun y => ?_) (lintegral_liminf_le hm)
  exact (hsq (absoluteColor_fatou hk hf ht (y,ω))).trans_eq
    (hsq.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt)

theorem capAbsolute_fatou (hk : Measurable κ) (hf : ∀ n, Measurable (F n))
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    capAbsolute κ H P ≤ liminf (fun n => capAbsolute κ (F n) P) atTop := by
  have hm n : Measurable (fun ω => min 1 (absoluteEnergy κ (F n) ω)) :=
    measurable_const.min (measurable_absoluteEnergy hk (hf n))
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_liminf_le hm)
  exact (min_le_min le_rfl (absoluteEnergy_fatou hk hf ht ω)).trans_eq
    (inf_liminf (1:ℝ≥0∞))

theorem cap_absolute_le_mean (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    capAbsolute κ H P ≤ 100 * (W.coloredRule a hk hκ).mean H := by
  obtain ⟨F,hf,hb,_,ht⟩ := ξ.simple_dominated hp
  refine (capAbsolute_fatou hk (fun n => (hf n).1.measurable) ht).trans ?_
  exact liminf_le_of_frequently_le (Eventually.of_forall fun n =>
    (W.simple_cap_absolute_le_mean a hk hκ hn (hf n)).trans
      (mul_le_mul' le_rfl ((W.coloredRule a hk hκ).mean_mono (hb n)))).frequently

theorem infinite_absolute_le_capped (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hs : ξ.SimpleField G) :
    P {ω | absoluteEnergy κ H ω = ∞} ≤ capAbsolute κ (H-G) P := by
  obtain ⟨C,hc,hb⟩ := simple_absolute_bound hk hκ hs
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min
    (measurable_absoluteEnergy hk (hp.sub hs.1).measurable)
  have h := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
  rw [one_mul] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω
  change 1 ≤ min 1 (absoluteEnergy κ (H-G) ω)
  have htop : absoluteEnergy κ (H-G) ω = ∞ := by
    by_contra hne
    have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨hne,ne_top_of_le_ne_top hc (hb ω)⟩))
      (absoluteEnergy_add_le hk (hp.sub hs.1).measurable G ω)
    rw [sub_add_cancel] at hfin
    exact hfin hω
  rw [htop,min_eq_left le_top]

theorem finite_absolute_of_integrable (hk : Measurable κ) (hκ : Integrable κ)
    (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H)
    (hi : (W.coloredRule a hk hκ).DaniellIntegrable H) :
    ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞ := by
  obtain ⟨F,hF,ht⟩ := hi
  simp only [fun n => (W.coloredRule a hk hκ).outerMean_eq (hp.sub (hF n).1)] at ht
  have hc := ENNReal.Tendsto.const_mul (a := 100) ht (.inr (by norm_num))
  rw [mul_zero] at hc
  have h := ge_of_tendsto' hc fun n => (infinite_absolute_le_capped hk hκ hp (hF n)).trans
    (W.cap_absolute_le_mean a hk hκ hn (hp.sub (hF n).1))
  simpa only [ae_iff,ne_eq,not_not] using nonpos_iff_eq_zero.mp h

end GaussianWhite
end LevyIntegration.Noise
