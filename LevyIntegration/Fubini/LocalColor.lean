module

public import LevyIntegration.Fubini.Envelope
public import LevyIntegration.Fubini.Colored

@[expose] public section

/-! # Local stochastic Fubini for spatially colored Gaussian noise -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {K U : Field d Ω} {w : α → ℝ}

theorem LocalIntegral.replace {I : Ω → ℝ} (hi : W.LocalIntegral K I)
    (hu : ξ.Predictable U) (he : U =ᵐ[(base d).prod P] K) :
    W.LocalIntegral U I := by
  have := ξ.isProbability
  have hs := (Measure.ae_ae_comm (μ := base d) (ν := P) (p := fun y ω => U (y,ω) = K (y,ω))
    (measurableSet_eq_fun hu.measurable hi.predictable.measurable)).mp
    (Measure.ae_ae_of_ae_prod he)
  have hf : ∀ᵐ ω ∂P, pathEnergy U ω ≠ ∞ := by
    filter_upwards [hi.finite,hs] with ω hω h
    refine ne_top_of_le_ne_top hω (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [h] with y hy
    simp only [energyDensity,hy]
  obtain ⟨J,hj⟩ := W.exists_local hu hf
  apply hj.congr
  filter_upwards [hs,hj.locality hi] with ω h h' using h' h

/-- The finite-energy envelope bounds the transformed fields. No energy
or L¹ bound on the kernel alone is imposed. -/
theorem colored_fubini_of_envelope [SFinite ρ] (W : ξ.GaussianWhite)
    (hp : ξ.JointPredictable H) (hκ : Measurable κ)
    (hc : ∀ a, Convolvable κ (H a) P) (hs : ColorExchange κ H ρ P)
    (hw : Integrable w ρ) (hk : ξ.Predictable K)
    (hf : ∀ᵐ ω ∂P, pathEnergy K ω ≠ ∞)
    (hb : ∀ a p, |color κ (H a) p| ≤ |w a| * |K p|) :
    HasFubini ρ P (W.LocalColoredIntegral κ) H := by
  obtain ⟨I,hI,he,hu,hi⟩ := W.fubini_of_envelope (hp.color hκ) hw hk hf hb
  exact ⟨I,hI,fun a => ⟨hκ,hp.section_predictable a,hc a,he a⟩,hu,hκ,hp.integral,hs.swap.1,
    hi.replace (hp.integral.color hκ) hs.swap.2⟩

end GaussianWhite

end LevyIntegration.Noise
