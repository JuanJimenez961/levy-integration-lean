module

public import LevyIntegration.Color.Cauchy

@[expose] public section

/-!
# Spatial coloring by completion

The second field is the predictable L²-space-time limit in probability of
all simple colorings in the original-field Daniell domain. Its definition
does not evaluate the Bochner convolution on the limiting field.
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

variable {G' : Field d Ω}

/-- A predictable representative of the spatial transform defined by completion. -/
structure ColorLimit (ξ : Noise d P) (κ : Space d → ℝ) (H G : Field d Ω) : Prop where
  source : ξ.Predictable H
  target : ξ.Predictable G
  tested : TestedIntegrable ξ κ H
  finite : ∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞
  limit : ∀ {F : ℕ → Field d Ω}, (∀ n, ξ.SimpleField (F n)) →
    Tendsto (fun n => testedEnergy ξ κ (H-F n)) atTop (𝓝 0) →
    Tendsto (fun n => capEnergy (color κ (F n)-G) P) atTop (𝓝 0)

theorem exists_colorLimit (W : ξ.GaussianWhite) (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hi : TestedIntegrable ξ κ H) :
    ∃ G, ColorLimit ξ κ H G := by
  obtain ⟨F,hf,ht⟩ := hi
  obtain ⟨G,hg,he,hc⟩ := capEnergy_complete (fun n => (hf n).1.color hk)
    (fun n => ae_of_all _ (simple_color_energy hk hκ (hf n)))
    (W.cap_color_cauchy hk hκ hp hf ht)
  exact ⟨G,hp,hg,⟨F,hf,ht⟩,he,fun {_} => W.cap_color_transfer hk hκ hp hg hf ht hc⟩

theorem ColorLimit.unique (hl : ColorLimit ξ κ H G) (hr : ColorLimit ξ κ H G')
    (hk : Measurable κ) : G =ᵐ[(base d).prod P] G' := by
  obtain ⟨F,hf,ht⟩ := hl.tested
  exact cap_limit_unique hl.target hr.target (fun n => (hf n).1.color hk)
    (hl.limit hf ht) (hr.limit hf ht)

theorem ColorLimit.congr (hl : ColorLimit ξ κ H G)
    (hp : ξ.Predictable G') (he : G =ᵐ[(base d).prod P] G') : ColorLimit ξ κ H G' := by
  let _ := ξ.isProbability
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, G (y,ω) = G' (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  refine ⟨hl.source,hp,hl.tested,?_,?_⟩
  · filter_upwards [hl.finite,h] with ω hω hy
    exact (lintegral_congr_ae (hy.mono fun y hy' => by simp only [energyDensity,hy'])).trans_ne hω
  · intro F hf ht
    exact (hl.limit hf ht).congr fun n => cap_congr ((EventuallyEq.refl _ _).sub he)

theorem colorLimit_of_convolvable (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hi : TestedIntegrable ξ κ H) (hc : Convolvable κ H P) :
    ColorLimit ξ κ H (color κ H) := by
  let _ := ξ.isProbability
  refine ⟨hp,hp.color hk,hi,?_,?_⟩
  · obtain ⟨F,hf,ht⟩ := hi
    have h := ge_of_tendsto' ht fun n => infinite_color_le_tested hk hκ hp hc (hf n)
    simpa only [ae_iff,ne_eq,not_not] using nonpos_iff_eq_zero.mp h
  · intro F hf ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => ?_)
    have h := simple_convolvable hk hκ (hf n)
    change capEnergy (color κ (F n)-color κ H) P ≤ _
    rw [cap_sub_comm,← cap_congr (hc.color_sub h)]
    exact cap_color_le_tested hk (hp.sub (hf n).1) (hc.sub h)

/-- On its ordinary domain the completed transform agrees with spatial convolution. -/
theorem ColorLimit.eq_color (hl : ColorLimit ξ κ H G) (hk : Measurable κ)
    (hκ : Integrable κ) (hc : Convolvable κ H P) :
    G =ᵐ[(base d).prod P] color κ H :=
  hl.unique (colorLimit_of_convolvable hk hκ hl.source hl.tested hc) hk

end GaussianWhite
end LevyIntegration.Noise
