module

public import LevyIntegration.Gaussian.Local
import all LevyIntegration.Variance.Covariance

@[expose] public section

/-! # Path energy integrated over an event -/

open MeasureTheory Set
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P}

theorem pathEnergy_integral {H : Field d Ω} {A : Set Ω}
    (ha : MeasurableSet A) (hs : ξ.SimpleField H) :
    (∫ z in Prod.snd ⁻¹' A, H z * H z ∂(base d).prod P) =
      ∫ ω in A, (pathEnergy H ω).toReal ∂P := by
  let _ := ξ.isProbability
  have hi := (fieldEnergy_ne_top_iff hs.1.measurable).mp hs.finite_energy
  have hm : MeasurableSet ((Prod.snd : ST d × Ω → Ω) ⁻¹' A) := ha.preimage measurable_snd
  simp_rw [← sq]
  rw [← integral_indicator hm,integral_prod_symm _ (hi.integrable_sq.indicator hm),
    ← integral_indicator ha]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  by_cases h : ω ∈ A
  · simp only [indicator,mem_preimage,h,↓reduceIte]
    exact integral_square (hs.1.measurable.comp measurable_prodMk_right).aemeasurable
  · simp [indicator,h]

end LevyIntegration.Noise.GaussianWhite
