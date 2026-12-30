module

public import LevyIntegration.Color.Rule
public import LevyIntegration.Gaussian.EnergyMean
import all LevyIntegration.Mixed.Mean

@[expose] public section

/-!
# Two-sided comparison of the original-field mean

For signed kernels the supremum is taken over simple predictable tests
*before* convolution. The extra jump term uses the usual jump Daniell mean.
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

/-- Expected capped Gaussian energy, maximized over dominated simple fields. -/
def testedEnergy (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) : ℝ≥0∞ :=
  ⨆ (F : Field d Ω) (_ : ξ.SimpleField F) (_ : ∀ z, |F z| ≤ |H z|), capEnergy (color κ F) P

theorem cap_le_tested (κ : Space d → ℝ) (hs : ξ.SimpleField G) (hb : ∀ z, |G z| ≤ |H z|) :
    capEnergy (color κ G) P ≤ testedEnergy ξ κ H :=
  le_iSup_of_le G (le_iSup_of_le hs (le_iSup_of_le hb le_rfl))

theorem tested_le_absolute (ξ : Noise d P) (κ : Space d → ℝ) (H : Field d Ω) :
    testedEnergy ξ κ H ≤ capAbsolute κ H P := by
  refine iSup_le fun G => iSup_le fun _ => iSup_le fun hb => lintegral_mono fun ω => ?_
  exact min_le_min le_rfl ((energy_le_absolute κ G ω).trans (absoluteEnergy_mono κ hb ω))

theorem tested_le_mean (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (H : Field d Ω) :
    testedEnergy ξ κ H ≤ 100 * (W.coloredRule a hk hκ).mean H := by
  refine iSup_le fun _ => iSup_le fun hs => iSup_le fun hb => ?_
  exact (W.simple_cap_color_le_mean a hk hκ hs).trans
    (mul_le_mul' le_rfl ((W.coloredRule a hk hκ).mean_mono hb))

def energyBound (x : ℝ≥0∞) := x + (2*x) ^ (1/2:ℝ)

theorem energyBound_mono : Monotone energyBound := fun _ _ h =>
  add_le_add h (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h) (by norm_num))

theorem energyBound_tendsto {u : ℕ → ℝ≥0∞} (ht : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => energyBound (u n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := 2) ht (.inr (by norm_num))
  have h' := ht.add (h.ennrpow_const (1/2:ℝ))
  rw [mul_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),zero_add] at h'
  exact h'

theorem PairIntegral.cap_bound (hi : W.PairIntegral H G I) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ ξ.daniellMean H + energyBound (capEnergy G P) := by
  obtain ⟨J,K,hj,hk,rfl⟩ := hi
  have hm : AEMeasurable (fun ω => min 1 ‖J ω‖ₑ) P :=
    aemeasurable_const.min (ξ.jump_laws.measurable hj).eNorm
  refine le_trans (lintegral_mono fun ω => MixedBasis.subadditive_cap (J ω) (K ω)) ?_
  rw [lintegral_add_left' hm]
  exact add_le_add (ξ.integral_dominated_mean _ _ hj.1 hj.2.1 (fun _ => le_rfl) hj.2)
    (hk.mean_bound.trans (W.mean_le_capped_pathEnergy G))

theorem colored_mean_le (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (H : Field d Ω) :
    (W.coloredRule a hk hκ).mean H ≤ ξ.daniellMean (a • H) + energyBound (testedEnergy ξ κ H) := by
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_
  change W.PairIntegral (a • F) (color κ F) I at hi
  refine hi.cap_bound.trans (add_le_add (ξ.levyRule.mean_mono fun z => ?_)
    (energyBound_mono (cap_le_tested κ hs hb)))
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

omit [MeasurableSpace Ω] in
private theorem scale_test (h : ∀ z, |G z| ≤ |(a • H) z|) :
    a • (a⁻¹ • G) = G ∧ ∀ z, |(a⁻¹ • G) z| ≤ |H z| := by
  by_cases ha : a = 0
  · subst a
    have hG : G = 0 := by
      funext z
      simpa using h z
    simp [hG]
  refine ⟨smul_inv_smul₀ ha G,fun z => ?_⟩
  have h' := mul_le_mul_of_nonneg_left (h z) (abs_nonneg a⁻¹)
  simpa only [Pi.smul_apply,smul_eq_mul,← abs_mul,← mul_assoc,inv_mul_cancel₀ ha,one_mul] using h'

theorem jump_mean_le_colored (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (H : Field d Ω) :
    ξ.daniellMean (a • H) ≤ (W.coloredRule a hk hκ).mean H + energyBound (testedEnergy ξ κ H) := by
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_
  obtain ⟨he,hb'⟩ := scale_test hb
  have hs' := hs.smul a⁻¹
  let G := color κ (a⁻¹ • F)
  obtain ⟨J,hj⟩ := W.exists_local (hs'.1.color hk)
    (ae_of_all _ (simple_color_energy hk hκ hs'))
  have hv : (W.coloredRule a hk hκ).value (a⁻¹ • F) (I+J) :=
    ⟨I,J,by rw [he]; exact ⟨hs.1,hi⟩,hj,rfl⟩
  have hm : AEMeasurable (fun ω => min 1 ‖(I+J) ω‖ₑ) P :=
    aemeasurable_const.min ((W.coloredRule a hk hκ).measurable hs' hv).eNorm
  calc
    _ ≤ ∫⁻ ω, min 1 ‖(I+J) ω‖ₑ + min 1 ‖J ω‖ₑ ∂P := by
      apply lintegral_mono
      intro ω
      simpa only [Pi.add_apply,add_neg_cancel_right,eNorm_neg] using
        MixedBasis.subadditive_cap (I ω + J ω) (-J ω)
    _ ≤ _ := by
      rw [lintegral_add_left' hm]
      exact add_le_add (le_iSup_of_le _ (le_iSup_of_le hs' (le_iSup_of_le hb'
        (le_iSup_of_le _ (le_iSup_of_le hv le_rfl)))))
        (hj.mean_bound.trans ((W.mean_le_capped_pathEnergy G).trans
          (energyBound_mono (cap_le_tested κ hs' hb'))))

end GaussianWhite
end LevyIntegration.Noise
