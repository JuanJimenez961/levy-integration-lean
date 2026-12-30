module

public import LevyIntegration.Gaussian.Mixed
public import LevyIntegration.Necessity
import all LevyIntegration.Gaussian.Mixed

@[expose] public section

/-! # Recovering Lévy admissibility from a mixed approximation

Subtracting the Gaussian contribution test by test bounds the jump
Daniell mean. The same simple sequence then establishes membership in
the original Lévy domain.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

theorem levy_mean_le_mixed (W : ξ.GaussianWhite) (σ : ℝ) (H : Field d Ω) :
    ξ.daniellMean H ≤ (W.mixedRule σ).mean H + (1 + ‖σ‖ₑ) * W.rule.mean H := by
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun X => iSup_le fun hx => ?_
  obtain ⟨Y,hy⟩ := W.exists_integral hs.1 hs.finite_energy
  let Z := fun ω => X ω + σ * Y ω
  have hz : (W.mixedRule σ).value F Z := ⟨X,Y,hx,hy,EventuallyEq.rfl⟩
  have hm : AEMeasurable (fun ω => min 1 ‖Z ω‖ₑ) P :=
    aemeasurable_const.min ((W.mixedRule σ).measurable hs hz).eNorm
  have hc : 1 + ‖σ‖ₑ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  calc
    _ ≤ ∫⁻ ω, min 1 ‖Z ω‖ₑ + (1 + ‖σ‖ₑ) * min 1 ‖Y ω‖ₑ ∂P := by
      refine lintegral_mono fun ω => ?_
      simpa only [Z,mul_neg,add_neg_cancel_right,eNorm_neg] using
        cap_bound σ (Z ω) (-Y ω)
    _ ≤ _ := by
      rw [lintegral_add_left' hm,lintegral_const_mul' _ _ hc]
      refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
      · exact le_iSup_of_le F (le_iSup_of_le hs (le_iSup_of_le hb
          (le_iSup_of_le Z (le_iSup_of_le hz le_rfl))))
      · exact le_iSup_of_le F (le_iSup_of_le hs (le_iSup_of_le hb
          (le_iSup_of_le Y (le_iSup_of_le hy le_rfl))))

theorem admissible_of_mixed (W : ξ.GaussianWhite) (σ : ℝ) (hp : ξ.Predictable H)
    {S : ℕ → Field d Ω} (hs : ∀ n, ξ.SimpleField (S n))
    (hm : Tendsto (fun n => (W.mixedRule σ).mean (H - S n)) atTop (𝓝 0))
    (hg : Tendsto (fun n => W.rule.mean (H - S n)) atTop (𝓝 0)) :
    ξ.admissible H := by
  have hc : 1 + ‖σ‖ₑ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  have hl := hm.add (ENNReal.Tendsto.const_mul hg (.inr hc))
  rw [mul_zero,add_zero] at hl
  refine DaniellIntegrable.admissible ⟨S,hs,?_⟩ hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) (fun n => ?_)
  rw [outerMean_eq (hp.sub (hs n).1)]
  exact W.levy_mean_le_mixed σ _

end LevyIntegration.Noise.GaussianWhite
