module

public import LevyIntegration.Color.Dominated
public import LevyIntegration.Color.Tested

@[expose] public section

/-! # Separating jump and colored Gaussian approximation errors -/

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

theorem colored_mean_tendsto_iff (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (F : ℕ → Field d Ω) :
    Tendsto (fun n => (W.coloredRule a hk hκ).mean (F n)) atTop (𝓝 0) ↔
    Tendsto (fun n => ξ.daniellMean (a • F n)) atTop (𝓝 0) ∧
      Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hc := ENNReal.Tendsto.const_mul (a := 100) h (.inr (by norm_num))
    rw [mul_zero] at hc
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => bot_le) (fun n => W.tested_le_mean a hk hκ (F n))
    have hw := h.add (energyBound_tendsto ht)
    rw [zero_add] at hw
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
      (fun _ => bot_le) (fun n => W.jump_mean_le_colored a hk hκ (F n)),ht⟩
  · rintro ⟨hj,ht⟩
    have hw := hj.add (energyBound_tendsto ht)
    rw [zero_add] at hw
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
      (fun _ => bot_le) (fun n => W.colored_mean_le a hk hκ (F n))

theorem colored_mean_dominated (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (ha : ξ.admissible (a • H))
    (he : ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞)
    (hf : ∀ n, Measurable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => (W.coloredRule a hk hκ).mean (F n)) atTop (𝓝 0) := by
  refine (W.colored_mean_tendsto_iff a hk hκ F).mpr
    ⟨dominated_mean_limit (hp.smul a) ha ?_ ?_,testedEnergy_dominated hk hp he hf hb ht⟩
  · intro n z
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n z) (abs_nonneg _)
  · intro z
    simpa only [Pi.smul_apply,smul_eq_mul,mul_zero] using (ht z).const_mul a

theorem colored_approximation_iff (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (hf : ∀ n, ξ.SimpleField (F n)) :
    Tendsto (fun n => (W.coloredRule a hk hκ).outerMean (H-F n)) atTop (𝓝 0) ↔
    Tendsto (fun n => ξ.outerMean (a • H - a • F n)) atTop (𝓝 0) ∧
      Tendsto (fun n => testedEnergy ξ κ (H-F n)) atTop (𝓝 0) := by
  simp only [fun n => (W.coloredRule a hk hκ).outerMean_eq (hp.sub (hf n).1),
    fun n => outerMean_eq ((hp.smul a).sub ((hf n).1.smul a))]
  simpa only [smul_sub] using W.colored_mean_tendsto_iff a hk hκ (fun n => H-F n)

theorem jump_admissible_of_integrable (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hi : (W.coloredRule a hk hκ).DaniellIntegrable H) :
    ξ.admissible (a • H) := by
  obtain ⟨F,hf,ht⟩ := hi
  have h := ((W.colored_approximation_iff a hk hκ hp hf).mp ht).1
  exact DaniellIntegrable.admissible ⟨fun n => a • F n,fun n => (hf n).smul a,h⟩ (hp.smul a)

theorem color_finite_of_integrable (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hc : Convolvable κ H P)
    (hi : (W.coloredRule a hk hκ).DaniellIntegrable H) :
    ∀ᵐ ω ∂P, pathEnergy (color κ H) ω ≠ ∞ := by
  obtain ⟨F,hf,ht⟩ := hi
  have h := ((W.colored_approximation_iff a hk hκ hp hf).mp ht).2
  have ht' := ge_of_tendsto' h fun n => infinite_color_le_tested hk hκ hp hc (hf n)
  simpa only [ae_iff,ne_eq,not_not] using nonpos_iff_eq_zero.mp ht'

theorem colored_integrable_of_absolute (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (ha : ξ.admissible (a • H))
    (he : ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞) :
    (W.coloredRule a hk hκ).DaniellIntegrable H := by
  obtain ⟨F,hf,_,hb,ht⟩ := ξ.simple_dominated hp
  refine ⟨F,hf,?_⟩
  simp only [fun n => (W.coloredRule a hk hκ).outerMean_eq (hp.sub (hf n).1)]
  exact W.colored_mean_dominated a hk hκ hp ha he (fun n => (hp.sub (hf n).1).measurable) hb
    (fun z => by simpa using (tendsto_const_nhds (x := H z)).sub (ht z))

theorem colored_integrable_iff (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    (W.coloredRule a hk hκ).DaniellIntegrable H ↔
      ξ.admissible (a • H) ∧ ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞ :=
  ⟨fun hi => ⟨jump_admissible_of_integrable hk hκ hp hi,
    finite_absolute_of_integrable hk hκ hn hp hi⟩,
   fun h => W.colored_integrable_of_absolute a hk hκ hp h.1 h.2⟩

end GaussianWhite
end LevyIntegration.Noise
