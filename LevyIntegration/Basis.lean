module

public import LevyIntegration.Daniell
public import LevyIntegration.IndicatorBasis

@[expose] public section

/-! # Simple integrals expressed solely through the values of the Lévy basis -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}


namespace Noise
variable {I : Ω → ℝ}

/-- Integrate a simple function by summing the values of the Lévy basis
on its nonzero level sets. No cutoff integral appears in this definition. -/
def SimpleValue (ξ : Noise d P) (F : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ h : ξ.SimpleField F, ∃ X : ℝ → Ω → ℝ,
    (∀ r ∈ h.nonzeroValues, ξ.BasisValue (F ⁻¹' {r}) (X r)) ∧
    I =ᵐ[P] ∑ r ∈ h.nonzeroValues, r • X r

theorem simple_value_iff :
    ξ.SimpleValue H I ↔ ξ.SimpleField H ∧ ξ.IsIntegral H I := by
  let _ := ξ.isProbability
  constructor
  · rintro ⟨h, X, hX, he⟩
    have hi := h.isIntegral_fibers ξ.simple_exists ξ.simple_continuity (X := X)
      (fun r hr => (basis_iff_integral
        (h.indicator_fiber (Finset.mem_erase.mp hr).1)).mp (hX r hr))
    exact ⟨h, hi.1, hi.2.congr (fun _ => EventuallyEq.refl _ _) he.symm⟩
  · rintro ⟨h,hi⟩
    have hf : ∀ r : ℝ, ∃ J, r ∈ h.nonzeroValues →
        ξ.IsIntegral ((H ⁻¹' {r}).indicator 1) J := by
      intro r
      by_cases hr : r ∈ h.nonzeroValues
      · obtain ⟨J,hJ⟩ := ξ.simple_exists _ (h.indicator_fiber (Finset.mem_erase.mp hr).1)
        exact ⟨J,fun _ => hJ⟩
      · exact ⟨0,fun h' => (hr h').elim⟩
    choose X hX using hf
    have hj := h.isIntegral_fibers ξ.simple_exists ξ.simple_continuity hX
    exact ⟨h, X, fun r hr => (basis_iff_integral
      (h.indicator_fiber (Finset.mem_erase.mp hr).1)).mpr (hX r hr),
      tendstoInMeasure_ae_unique hi.2 hj.2⟩

/-- Any representation by a finite sum of predictable indicators gives
the same value, even if the sets overlap. -/
theorem basis_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (B : ι → Set (ST d × Ω)) {X : ι → Ω → ℝ}
    (hB : ∀ i ∈ s, ξ.SimpleField ((B i).indicator 1))
    (hX : ∀ i ∈ s, ξ.BasisValue (B i) (X i)) :
    ξ.IsIntegral (∑ i ∈ s, c i • (B i).indicator (1 : Field d Ω)) (∑ i ∈ s, c i • X i) :=
  ξ.isIntegral_indicator_sum ξ.simple_exists ξ.simple_continuity s c B hB
    (fun i hi => (basis_iff_integral (hB i hi)).mp (hX i hi))

end Noise

end LevyIntegration
