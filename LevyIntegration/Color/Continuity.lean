module

public import LevyIntegration.Color.Signed
public import LevyIntegration.Rules.Basis

@[expose] public section

/-! # Order continuity before spatial convolution, including signed kernels -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem colored_order_continuous (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) : (W.coloredRule a hk hκ).OrderContinuousOnSimple := by
  intro S hs F hf hb ht
  obtain ⟨C,hc,hb'⟩ := simple_absolute_bound hk hκ hs
  exact W.colored_mean_dominated a hk hκ hs.1 (hs.smul a).admissible
    (ae_of_all _ fun ω => ne_top_of_le_ne_top hc (hb' ω)) (fun n => (hf n).measurable) hb ht

theorem pure_integrable_iff_tested (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (W.coloredRule 0 hk hκ).DaniellIntegrable H ↔ TestedIntegrable ξ κ H := by
  rw [W.colored_integrable_iff_tested 0 hk hκ hp,zero_smul]
  exact and_iff_right ξ.simpleField_zero.admissible

theorem tested_dominated (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (hi : TestedIntegrable ξ κ H)
    {F : ℕ → Field d Ω} (hf : ∀ n, ξ.Predictable (F n))
    (hb : ∀ n z, |F n z| ≤ |H z|) (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) :=
  ((W.colored_mean_tendsto_iff 0 hk hκ F).mp
    (((W.pure_integrable_iff_tested hk hκ hp).mpr hi).dominated (W.colored_order_continuous 0 hk hκ)
      hp hf hb ht)).2

theorem tested_mono_field (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hi : TestedIntegrable ξ κ H) (hb : ∀ z, |G z| ≤ |H z|) :
    TestedIntegrable ξ κ G :=
  (W.pure_integrable_iff_tested hk hκ hg).mp
    (((W.pure_integrable_iff_tested hk hκ hp).mpr hi).mono
      (W.colored_order_continuous 0 hk hκ) hp hg hb)

theorem tested_criterion (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    TestedIntegrable ξ κ H ↔ ∀ F : ℕ → Field d Ω, (∀ n, ξ.Predictable (F n)) →
      (∀ n z, |F n z| ≤ |H z|) → (∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) →
        Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) := by
  refine ⟨fun h _ => W.tested_dominated hk hκ hp h,fun h => ?_⟩
  obtain ⟨S,hs,_,he,ht⟩ := ξ.simple_dominated hp
  exact ⟨S,hs,h _ (fun n => hp.sub (hs n).1) he (fun z => by
    simpa using (tendsto_const_nhds (x := H z)).sub (ht z))⟩

end GaussianWhite
end LevyIntegration.Noise
