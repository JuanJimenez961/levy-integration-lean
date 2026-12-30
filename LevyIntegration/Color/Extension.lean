module

public import LevyIntegration.Color.Comparison

@[expose] public section

/-! # Identification of the original-field Daniell extension -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem PairIntegral.tendsto_of_cap_errors {F L : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hj : ∀ n, W.PairIntegral (F n) (L n) (I-K n))
    (h1 : Tendsto (fun n => ξ.daniellMean (F n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => capEnergy (L n) P) atTop (𝓝 0)) :
    TendstoInMeasure P K atTop I := by
  have hl := h1.add (energyBound_tendsto h2)
  rw [zero_add] at hl
  have hu : TendstoInMeasure P (fun n => I-K n) atTop (fun _ => 0) :=
    in_measure_of_mean (fun n => (hj n).aemeasurable)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun _ => bot_le) (fun n => (hj n).cap_bound))
  rw [tendstoInMeasure_iff_norm] at hu ⊢
  intro ε hε
  simpa only [Pi.sub_apply,sub_zero,norm_sub_rev (I _) (K _ _)] using hu ε hε

theorem PairIntegral.tendsto_colored (hi : W.PairIntegral (a • H) (color κ H) I)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hf : ∀ n, ξ.SimpleField (F n)) (hv : ∀ n, (W.coloredRule a hk hκ).value (F n) (K n))
    (ht : Tendsto (fun n => (W.coloredRule a hk hκ).outerMean (H-F n)) atTop (𝓝 0)) :
    TendstoInMeasure P K atTop I := by
  have hj n := hi.colored_sub hk hp (hf n).1 hc (simple_convolvable hk hκ (hf n)) (hv n)
  simp only [fun n => (W.coloredRule a hk hκ).outerMean_eq (hp.sub (hf n).1)] at ht
  obtain ⟨h1,h2⟩ := (W.colored_mean_tendsto_iff a hk hκ (fun n => H-F n)).mp ht
  exact PairIntegral.tendsto_of_cap_errors hj h1
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
      (fun n => cap_color_le_tested hk (hp.sub (hf n).1) (hc.sub (simple_convolvable hk hκ (hf n)))))

theorem PairIntegral.extension_colored (hi : W.PairIntegral (a • H) (color κ H) I)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) (hd : (W.coloredRule a hk hκ).DaniellIntegrable H) :
    (W.coloredRule a hk hκ).Extension H I := by
  obtain ⟨F,hf,ht⟩ := hd
  choose K hv using fun n => (W.coloredRule a hk hκ).exists_value _ (hf n)
  exact ⟨F,K,hf,hv,ht,hi.tendsto_colored hk hκ hp hc hf hv ht⟩

/-- For any signed integrable kernel on the domain where the spatial convolution
exists, the extension equals the jump integral plus the Gaussian integral
of the transformed field. -/
theorem colored_extension_iff (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (hc : Convolvable κ H P) :
    (W.coloredRule a hk hκ).Extension H I ↔
      (W.coloredRule a hk hκ).DaniellIntegrable H ∧ W.PairIntegral (a • H) (color κ H) I := by
  refine ⟨fun hi => ⟨hi.integrable,?_⟩,fun h => h.2.extension_colored hk hκ hp hc h.1⟩
  obtain ⟨J,hj⟩ := (W.pair_criterion (hp.smul a) (hp.color hk)).mpr
    ⟨jump_admissible_of_integrable hk hκ hp hi.integrable,
      color_finite_of_integrable hk hκ hp hc hi.integrable⟩
  exact hj.congr ((hj.extension_colored hk hκ hp hc hi.integrable).unique hi hp)

theorem colored_extension_of_absolute (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (he : ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞)
    (hi : W.PairIntegral (a • H) (color κ H) I) :
    (W.coloredRule a hk hκ).Extension H I := by
  let _ := ξ.isProbability
  exact hi.extension_colored hk hκ hp (convolvable_of_absolute hk hp.measurable he)
    (W.colored_integrable_of_absolute a hk hκ hp hi.finite.1 he)

/-- Identification for a nonnegative kernel, without a prior assumption
of absolute integrability of the spatial convolution. -/
theorem colored_extension_iff_of_nonneg (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    (W.coloredRule a hk hκ).Extension H I ↔
      (∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞) ∧ W.PairIntegral (a • H) (color κ H) I := by
  let _ := ξ.isProbability
  refine ⟨fun hi => ?_,fun h => colored_extension_of_absolute hk hκ hp h.1 h.2⟩
  have he := finite_absolute_of_integrable hk hκ hn hp hi.integrable
  exact ⟨he,((W.colored_extension_iff a hk hκ hp
    (convolvable_of_absolute hk hp.measurable he)).mp hi).2⟩

theorem colored_original_criterion (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    (∃ I, (W.coloredRule a hk hκ).Extension H I) ↔
      ξ.admissible (a • H) ∧ ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞ := by
  refine ⟨fun ⟨_,hi⟩ => (W.colored_integrable_iff a hk hκ hn hp).mp hi.integrable,?_⟩
  rintro ⟨ha,he⟩
  obtain ⟨I,hi⟩ := (W.pair_criterion (hp.smul a) (hp.color hk)).mpr
    ⟨ha,he.mono fun ω hω => ne_top_of_le_ne_top hω (energy_le_absolute κ H ω)⟩
  exact ⟨I,colored_extension_of_absolute hk hκ hp he hi⟩

theorem pair_pure_iff (W : ξ.GaussianWhite) :
    W.PairIntegral 0 G I ↔ W.LocalIntegral G I := by
  refine ⟨?_,fun h => ⟨0,I,ξ.jump_laws.zero,h,(zero_add _).symm⟩⟩
  rintro ⟨J,K,hj,hk,rfl⟩
  refine hk.congr ?_
  simpa only [zero_add] using
    (ξ.jump_laws.unique ξ.jump_laws.zero hj).add (EventuallyEq.refl (ae P) K)

theorem pure_colored_original_criterion (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    (∃ I, (W.coloredRule 0 hk hκ).Extension H I) ↔ ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞ := by
  rw [W.colored_original_criterion 0 hk hκ hn hp,zero_smul]
  exact and_iff_right ξ.simpleField_zero.admissible

theorem pure_colored_original_iff (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    (W.coloredRule 0 hk hκ).Extension H I ↔
      (∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞) ∧ W.LocalColoredIntegral κ H I := by
  let _ := ξ.isProbability
  rw [W.colored_extension_iff_of_nonneg 0 hk hκ hn hp,zero_smul,W.pair_pure_iff]
  exact ⟨fun h => ⟨h.1,hk,hp,convolvable_of_absolute hk hp.measurable h.1,h.2⟩,
    fun h => ⟨h.1,h.2.value⟩⟩

end GaussianWhite
end LevyIntegration.Noise
