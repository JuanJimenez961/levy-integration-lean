module

public import LevyIntegration.Algebra.Integral

@[expose] public section

/-! # Deterministic fields and values on sets of finite measure -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Lift a deterministic integrand to the space of random fields. -/
def deterministic (f : ST d → ℝ) : Field d Ω := fun z => f z.1

namespace Noise

variable (ξ : Noise d P)

theorem deterministic_predictable {f : ST d → ℝ} (hf : Measurable f) :
    ξ.Predictable (deterministic f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  refine ⟨hf.comp measurable_fst, ?_⟩
  rw [← BorelSpace.measurable_eq]
  exact hf.comp (ht.prodMk measurable_snd)

variable {ξ : Noise d P} {I : Ω → ℝ} {D : Set (ST d)}

/-- The deterministic-set indicator is simple even when the set is unbounded. -/
theorem simpleField_set (ξ : Noise d P) (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    ξ.SimpleField ((Prod.fst ⁻¹' D).indicator (fun _ => (1:ℝ))) := by
  refine ⟨(ξ.predictableRegion_of_measurable hm).indicator ⟨measurable_const,
    measurable_const⟩, ?_, D,hm,hf,fun z hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hz) _⟩
  refine ((finite_singleton (1:ℝ)).insert 0).subset ?_
  rintro _ ⟨z,rfl⟩
  by_cases h : z.1 ∈ D <;> simp [indicator,h]

theorem basisValue_exists (ξ : Noise d P) (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    ∃ X, ξ.BasisValue (Prod.fst ⁻¹' D) X := by
  have hs := ξ.simpleField_set hm hf
  obtain ⟨X,hX⟩ := ξ.simple_exists _ hs
  exact ⟨X,(basis_iff_integral hs).mpr hX⟩

/-- The indicator integral agrees with the Lévy basis on a deterministic set. -/
theorem basis_deterministic_iff {A : Set (ST d)} (ha : MeasurableSet A)
    (ha' : base d A ≠ ∞) :
    ξ.BasisValue (Prod.fst ⁻¹' A) I ↔ ξ.IsIntegral (deterministic (A.indicator 1)) I := by
  let U : Set (ST d × Ω) := Prod.fst ⁻¹' A
  have he : U.indicator (fun _ => (1:ℝ)) = deterministic (A.indicator 1) := by
    funext z
    by_cases h : z.1 ∈ A <;> simp [U, deterministic, h]
  rw [← he]
  exact basis_iff_integral (ξ.simpleField_set ha ha')

/-- Existence of a measurable basis value on a deterministic finite-measure set. -/
theorem exists_basis_deterministic (ξ : Noise d P) {A : Set (ST d)}
    (ha : MeasurableSet A) (ha' : base d A ≠ ∞) :
    ∃ I : Ω → ℝ, Measurable I ∧ ξ.BasisValue (Prod.fst ⁻¹' A) I := by
  have hs := ξ.simpleField_set ha ha'
  obtain ⟨Z,hZ,h⟩ := integral_exists_measurable hs.1 hs.admissible
  exact ⟨hZ.mk Z, hZ.measurable_mk, (basis_iff_integral hs).mpr
    ⟨h.1, h.2.congr (fun _ => Filter.EventuallyEq.rfl) hZ.ae_eq_mk⟩⟩

end Noise
end LevyIntegration
