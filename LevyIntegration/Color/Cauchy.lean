module

public import LevyIntegration.Color.Complete
public import LevyIntegration.Color.Continuity

@[expose] public section

/-! # Cauchy control of transformed fields from original tests -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {S : Field d Ω} {F L : ℕ → Field d Ω}

theorem cap_congr [SFinite P] (he : H =ᵐ[(base d).prod P] G) :
    capEnergy H P = capEnergy G P := by
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, H (y,ω) = G (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  exact congrArg (min 1) (lintegral_congr_ae (hω.mono fun y hy => by
    simp only [energyDensity,hy]))

theorem cap_color_error (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hs : ξ.SimpleField S) (hg : ξ.SimpleField G) :
    capEnergy (color κ S-color κ G) P ≤
      100 * ((W.coloredRule a hk hκ).mean (H-S) + (W.coloredRule a hk hκ).mean (H-G)) := by
  let _ := ξ.isProbability
  rw [← cap_congr ((simple_convolvable hk hκ hs).color_sub (simple_convolvable hk hκ hg))]
  refine (W.simple_cap_color_le_mean a hk hκ (hs.sub hg)).trans (mul_le_mul' le_rfl ?_)
  have h := (W.colored_order_continuous a hk hκ).mean_sub_le (hp.sub hg.1) (H-S)
  rw [sub_sub_sub_cancel_left,add_comm] at h
  exact h

theorem colored_mean_zero_iff (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (F : ℕ → Field d Ω) :
    Tendsto (fun n => (W.coloredRule 0 hk hκ).mean (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) := by
  rw [W.colored_mean_tendsto_iff]
  refine and_iff_right ?_
  have h : ξ.daniellMean 0 = 0 := ξ.levyRule.mean_zero
  simp only [zero_smul,h]
  exact tendsto_const_nhds

theorem cap_color_cauchy (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hf : ∀ n, ξ.SimpleField (F n))
    (ht : Tendsto (fun n => testedEnergy ξ κ (H-F n)) atTop (𝓝 0)) :
    Tendsto (fun ij : ℕ × ℕ => capEnergy (color κ (F ij.1)-color κ (F ij.2)) P) atTop (𝓝 0) := by
  have hl := (W.colored_mean_zero_iff hk hκ (fun n => H-F n)).mpr ht
  rw [← prod_atTop_atTop_eq]
  have h := ENNReal.Tendsto.const_mul (a := 100)
    ((hl.comp tendsto_fst).add (hl.comp tendsto_snd)) (.inr (by norm_num))
  rw [zero_add,mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun ij => W.cap_color_error 0 hk hκ hp (hf ij.1) (hf ij.2))

theorem cap_color_transfer (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hf : ∀ n, ξ.SimpleField (F n))
    (ht : Tendsto (fun n => testedEnergy ξ κ (H-F n)) atTop (𝓝 0))
    (hc : Tendsto (fun n => capEnergy (color κ (F n)-G) P) atTop (𝓝 0))
    (hl : ∀ n, ξ.SimpleField (L n))
    (hv : Tendsto (fun n => testedEnergy ξ κ (H-L n)) atTop (𝓝 0)) :
    Tendsto (fun n => capEnergy (color κ (L n)-G) P) atTop (𝓝 0) := by
  have h1 := (W.colored_mean_zero_iff hk hκ (fun n => H-L n)).mpr hv
  have h2 := (W.colored_mean_zero_iff hk hκ (fun n => H-F n)).mpr ht
  have h := ENNReal.Tendsto.const_mul (a := 100) (h1.add h2) (.inr (by norm_num))
  have hw := ENNReal.Tendsto.const_mul (a := 2) (h.add hc) (.inr (by norm_num))
  simp only [zero_add,mul_zero] at hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => bot_le)
    (fun n => ?_)
  exact (cap_sub_triangle _ _ hg ((hf n).1.color hk)).trans (mul_le_mul' le_rfl
    (add_le_add (W.cap_color_error 0 hk hκ hp (hl n) (hf n)) le_rfl))

end GaussianWhite
end LevyIntegration.Noise
