module

public import LevyIntegration.Color.Identification
public import LevyIntegration.Rules.Pathwise

@[expose] public section

/-! # Pathwise domination on the signed original-field domain -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem colored_local (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    (W.coloredRule a hk hκ).Local := by
  intro S _ Z hv A ha hz
  obtain ⟨I,J,hi,hj,rfl⟩ := hv
  have h1 := ξ.jump_laws.locality hi ξ.jump_laws.zero ha (fun ω hw y => by
    simp only [Pi.smul_apply,hz ω hw y,smul_zero,Pi.zero_apply])
  have h2 := W.laws.locality hj W.laws.zero ha (fun ω hw y => by
    simp [color,spatial,hz ω hw])
  simpa only [add_zero] using h1.add h2

variable {F : ℕ → Field d Ω}

/-- The index from which the entire space-time field vanishes may depend on
the sample. No measurability of that index is needed. -/
theorem tested_eventually_zero (ξ : Noise d P) (hk : Measurable κ)
    (hz : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ y, F n (y,ω) = 0) :
    Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hex (n : ℕ) : ∃ S, ξ.SimpleField S ∧ (∀ z, |S z| ≤ |F n z|) ∧
      (ε < testedEnergy ξ κ (F n) → ε < capEnergy (color κ S) P) := by
    by_cases h : ε < testedEnergy ξ κ (F n)
    · simp only [testedEnergy,lt_iSup_iff] at h
      obtain ⟨S,hs,hb,ht⟩ := h
      exact ⟨S,hs,hb,fun _ => ht⟩
    · exact ⟨0,ξ.simpleField_zero,fun z => by simp,fun h' => (h h').elim⟩
  choose S hs hb he using hex
  have ht : Tendsto (fun n => capEnergy (color κ (S n)) P) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => measurable_const.min (measurable_pathEnergy ((hs n).1.color hk)))
      (fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
    filter_upwards [hz] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    have hu (y) : S n (y,ω) = 0 := by simpa only [hn,abs_zero,abs_nonpos_iff] using hb n (y,ω)
    simp [pathEnergy,energyDensity,color,spatial,hu]
  filter_upwards [ht.eventually_le_const hε] with n hn
  exact le_of_not_gt fun h => (he n h).not_ge hn

theorem tested_of_pathDominated (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) (hi : TestedIntegrable ξ κ H)
    (hb : PathDominated P G H) : TestedIntegrable ξ κ G := by
  exact (W.pure_integrable_iff_tested hk hκ hg).mp
    (((W.pure_integrable_iff_tested hk hκ hp).mpr hi).of_pathDominated
      (W.colored_order_continuous 0 hk hκ) (W.colored_local 0 hk hκ) hp hg hb)

theorem colored_of_pathDominated (W : ξ.GaussianWhite) (a : ℝ)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hi : (W.coloredRule a hk hκ).DaniellIntegrable H) (hb : PathDominated P G H) :
    (W.coloredRule a hk hκ).DaniellIntegrable G := by
  exact hi.of_pathDominated (W.colored_order_continuous a hk hκ) (W.colored_local a hk hκ) hp hg hb

end GaussianWhite
end LevyIntegration.Noise
