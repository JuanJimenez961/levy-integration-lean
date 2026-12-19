module

public import LevyIntegration.Basis
public import LevyIntegration.Majorants
public import LevyIntegration.DaniellMean

@[expose] public section

/-! # The integral defined by finite sums and the Daniell mean -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}


namespace Noise
variable {I : Ω → ℝ}

/-- The distances to zero of simple integrals, computed directly
by finite sums of values of the Lévy basis. -/
def simpleMean (ξ : Noise d P) (K : Field d Ω) : ℝ≥0∞ :=
  ⨆ (F : Field d Ω) (_ : ∀ z, |F z| ≤ K z)
    (J : Ω → ℝ) (_ : ξ.SimpleValue F J), ∫⁻ ω, min 1 ‖J ω‖ₑ ∂P

/-- Infimum over majorants that are pointwise suprema of simple fields. -/
def outerMean (ξ : Noise d P) (H : Field d Ω) : ℝ≥0∞ :=
  ⨅ (K : Field d Ω) (_ : ξ.FromBelow K) (_ : ∀ z, |H z| ≤ K z), ξ.simpleMean K

/-- The Daniell mean of the errors tends to zero and the corresponding
finite sums converge in probability. The characteristic criterion is separate. -/
def Extension (ξ : Noise d P) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ (S : ℕ → Field d Ω) (K : ℕ → Ω → ℝ), (∀ j, ξ.SimpleValue (S j) (K j)) ∧
    Tendsto (fun j => ξ.outerMean (H - S j)) atTop (𝓝 0) ∧
    TendstoInMeasure P K atTop I

theorem outerMean_eq (hH : ξ.Predictable H) : ξ.outerMean H = ξ.daniellMean H := by
  apply le_antisymm
  · refine iInf_le_of_le (fun z => |H z|) (iInf_le_of_le (abs_fromBelow hH)
      (iInf_le_of_le (fun _ => le_rfl) ?_))
    refine iSup_le fun F => iSup_le fun hb => iSup_le fun J => iSup_le fun hJ => ?_
    obtain ⟨hF, hi⟩ := simple_value_iff.mp hJ
    exact integral_mean_le hF hb hi
  · refine le_iInf fun K => le_iInf fun _ => le_iInf fun hk => ?_
    refine iSup_le fun F => iSup_le fun hf => iSup_le fun hb =>
      iSup_le fun J => iSup_le fun hj => ?_
    exact le_iSup_of_le F (le_iSup_of_le (fun z => (hb z).trans (hk z))
      (le_iSup_of_le J (le_iSup_of_le (simple_value_iff.mpr ⟨hf,hj⟩) le_rfl)))

theorem extension_iff_daniell (hH : ξ.Predictable H) :
    ξ.Extension H I ↔ ξ.Daniell H I := by
  rw [daniell_iff_mean]
  constructor
  · rintro ⟨S,K,hk,hm,ht⟩
    have hs := fun j => (simple_value_iff.mp (hk j)).1
    have e := fun j => outerMean_eq (hH.sub (hs j).1)
    exact ⟨S,hs,by simpa only [e] using hm,K,fun j => (simple_value_iff.mp (hk j)).2,ht⟩
  · rintro ⟨S,hs,hm,K,hk,ht⟩
    have e := fun j => outerMean_eq (hH.sub (hs j).1)
    exact ⟨S,K,fun j => simple_value_iff.mpr ⟨hs j,hk j⟩,by simpa only [e] using hm,ht⟩

theorem Extension.unique {J : Ω → ℝ} (hi : ξ.Extension H I) (hj : ξ.Extension H J)
    (hH : ξ.Predictable H) : I =ᵐ[P] J :=
  ((extension_iff_daniell hH).mp hi).unique ((extension_iff_daniell hH).mp hj) hH
    ξ.simple_exists

/-- Equality of both integral definitions on the characteristic domain. -/
theorem integral_iff_extension (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ξ.IsIntegral H I ↔ ξ.Extension H I :=
  (integral_iff_daniell hH ha).trans (extension_iff_daniell hH).symm

theorem extension_exists (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ∃ I, ξ.Extension H I := by
  obtain ⟨I,hi⟩ := integral_exists hH ha
  exact ⟨I,(integral_iff_extension hH ha).mp hi⟩

end Noise

end LevyIntegration
