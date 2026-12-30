module

public import LevyIntegration.Color.Gluing
public import LevyIntegration.Regularity.Rules

@[expose] public section

/-!
# Original-field colored integrals as càdlàg processes

The hypotheses concern only the predictable field and the energy of dominated
simple tests. A single completed spatial transform works for all horizons.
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

theorem LocalColorLimit.process_iff (hc : LocalColorLimit ξ κ H G) (W : ξ.GaussianWhite)
    (a : ℝ) (hk : Measurable κ) (hκ : Integrable κ) :
    (W.coloredRule a hk hκ).IsProcess H X ↔ W.PairProcess (a • H) G X := by
  constructor
  · intro hx
    refine ⟨hc.source.smul a,hc.target,fun t => ?_⟩
    rw [MixedBasis.upTo_smul]
    exact ((hc.restriction t).extension_iff W a hk hκ).mp (hx.value t)
  · intro hx
    refine ⟨hc.source,fun t => ((hc.restriction t).extension_iff W a hk hκ).mpr ?_⟩
    rw [← MixedBasis.upTo_smul]
    exact hx.value t

theorem original_process_iff (W : ξ.GaussianWhite) (a : ℝ)
    (hk : Measurable κ) (hκ : Integrable κ) :
    (W.coloredRule a hk hκ).IsProcess H X ↔
      ∃ G, LocalColorLimit ξ κ H G ∧ W.PairProcess (a • H) G X := by
  refine ⟨fun hx => ?_,fun ⟨_,hc,hy⟩ => (hc.process_iff W a hk hκ).mpr hy⟩
  have ht : LocallyTested ξ κ H := fun t =>
    ((W.colored_integrable_iff_tested a hk hκ (hx.predictable.upTo t)).mp
      (hx.value t).integrable).2
  obtain ⟨G,hg⟩ := W.exists_localColorLimit hk hκ hx.predictable ht
  exact ⟨G,hg,(hg.process_iff W a hk hκ).mp hx⟩

theorem original_process_finite (hk : Measurable κ) (hκ : Integrable κ)
    (hx : (W.coloredRule a hk hκ).IsProcess H X) :
    ξ.LocallyAdmissible (a • H) ∧ LocallyTested ξ κ H := by
  obtain ⟨G,hg,hy⟩ := (W.original_process_iff a hk hκ).mp hx
  exact ⟨hy.finite.1,hg.tested⟩

theorem original_process_criterion (W : ξ.GaussianWhite) (a : ℝ)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (∃ X, (W.coloredRule a hk hκ).IsProcess H X ∧ Adapted ξ.F X ∧
      ∀ ω, IsCadlag (fun t => X t ω)) ↔ ξ.LocallyAdmissible (a • H) ∧ LocallyTested ξ κ H := by
  refine ⟨fun ⟨_,hx,_⟩ => original_process_finite hk hκ hx, ?_⟩
  rintro ⟨ha,ht⟩
  obtain ⟨G,hg⟩ := W.exists_localColorLimit hk hκ hp ht
  obtain ⟨X,hx,had,hc⟩ := (W.pair_process_criterion (hp.smul a) hg.target).mpr ⟨ha,hg.finite⟩
  exact ⟨X,(hg.process_iff W a hk hκ).mpr hx,had,hc⟩

theorem original_adapted (hk : Measurable κ) (hκ : Integrable κ)
    (hx : (W.coloredRule a hk hκ).IsProcess H X) : Adapted ξ.F X := by
  obtain ⟨_,_,hy⟩ := (W.original_process_iff a hk hκ).mp hx
  exact hy.adapted

theorem colored_regular (W : ξ.GaussianWhite) (a : ℝ) (hk : Measurable κ)
    (hκ : Integrable κ) : (W.coloredRule a hk hκ).Regular :=
  SimpleRule.regular_of_adapted (W.colored_order_continuous a hk hκ)
    (W.colored_local a hk hκ) (fun hx => original_adapted hk hκ hx)

theorem original_cadlag (hk : Measurable κ) (hκ : Integrable κ)
    (hx : (W.coloredRule a hk hκ).IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  exact hx.cadlag (W.colored_regular a hk hκ) hr

theorem original_stopped (hk : Measurable κ) (hκ : Integrable κ)
    (hx : (W.coloredRule a hk hκ).IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ξ.F τ) :
    (W.coloredRule a hk hκ).IsProcess (stopAt τ H) (stoppedProcess X τ) := by
  exact hx.stopped (W.colored_order_continuous a hk hκ) (W.colored_local a hk hκ) hτ hr

theorem pure_original_process_criterion (W : ξ.GaussianWhite) (hk : Measurable κ)
    (hκ : Integrable κ) (hp : ξ.Predictable H) :
    (∃ X, (W.coloredRule 0 hk hκ).IsProcess H X ∧ Adapted ξ.F X ∧
      ∀ ω, Continuous (fun t => X t ω)) ↔ LocallyTested ξ κ H := by
  refine ⟨fun ⟨_,hx,_⟩ => (original_process_finite hk hκ hx).2, fun ht => ?_⟩
  obtain ⟨G,hg⟩ := W.exists_localColorLimit hk hκ hp ht
  obtain ⟨X,hx,_,_,hc⟩ := W.exists_continuous hg.target hg.finite
  refine ⟨X,⟨hp,fun t => ((hg.restriction t).extension_iff W 0 hk hκ).mpr ?_⟩,hx.adapted,hc⟩
  rw [zero_smul,W.pair_pure_iff]
  exact hx.value t

end GaussianWhite
end LevyIntegration.Noise
