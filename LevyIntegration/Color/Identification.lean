module

public import LevyIntegration.Color.Realization

@[expose] public section

/-! # Original-field Daniell integrals via completed spatial coloring -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem PairIntegral.extension_colorLimit (hi : W.PairIntegral (a • H) G I)
    (hk : Measurable κ) (hκ : Integrable κ) (hc : ColorLimit ξ κ H G) :
    (W.coloredRule a hk hκ).Extension H I := by
  obtain ⟨S,hs,ht⟩ := (W.colored_integrable_iff_tested a hk hκ hc.source).mpr
    ⟨hi.finite.1,hc.tested⟩
  choose K hv using fun n => (W.coloredRule a hk hκ).exists_value _ (hs n)
  refine ⟨S,K,hs,hv,ht,?_⟩
  obtain ⟨h1,h2⟩ := (W.colored_approximation_iff a hk hκ hc.source hs).mp ht
  simp only [fun n => outerMean_eq (hi.predictable.1.sub ((hs n).1.smul a))] at h1
  have hj n : W.PairIntegral (a • H - a • S n) (G-color κ (S n)) (I-K n) :=
    hi.sub (hv n)
  exact PairIntegral.tendsto_of_cap_errors hj h1
    ((hc.limit hs h2).congr fun n => cap_sub_comm _ _ _)

theorem ColorLimit.extension_iff (hc : ColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    (W.coloredRule a hk hκ).Extension H I ↔ W.PairIntegral (a • H) G I := by
  refine ⟨fun hi => ?_,fun hi => hi.extension_colorLimit hk hκ hc⟩
  obtain ⟨J,hj⟩ := (W.pair_criterion (hc.source.smul a) hc.target).mpr
    ⟨jump_admissible_of_integrable hk hκ hc.source hi.integrable,hc.finite⟩
  exact hj.congr ((hj.extension_colorLimit hk hκ hc).unique hi hc.source)

/-- Signed integrable kernels, without a pointwise convolution hypothesis.
Only approximation on the original predictable field enters the left side. -/
theorem signed_completed_iff (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (W.coloredRule a hk hκ).Extension H I ↔
      ∃ G, ColorLimit ξ κ H G ∧ W.PairIntegral (a • H) G I := by
  refine ⟨fun hi => ?_,fun ⟨_,hc,hj⟩ => hj.extension_colorLimit hk hκ hc⟩
  obtain ⟨G,hg⟩ := W.exists_colorLimit hk hκ hp
    (((W.colored_integrable_iff_tested a hk hκ hp).mp hi.integrable).2)
  exact ⟨G,hg,(hg.extension_iff W a hk hκ).mp hi⟩

theorem pure_completed_iff (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (W.coloredRule 0 hk hκ).Extension H I ↔
      ∃ G, ColorLimit ξ κ H G ∧ W.LocalIntegral G I := by
  simp only [W.signed_completed_iff 0 hk hκ hp,zero_smul,W.pair_pure_iff]

end GaussianWhite
end LevyIntegration.Noise
