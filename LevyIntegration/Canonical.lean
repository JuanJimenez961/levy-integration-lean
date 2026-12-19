module

public import LevyIntegration.CanonicalBase
public import LevyIntegration.CompensatedL2
public import LevyIntegration.Patch

@[expose] public section

/-! # Existence and the localized Lévy–Itô decomposition -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}


private theorem restrict_limit {F : ℕ → Ω → ℝ} {I : Ω → ℝ}
    (h : TendstoInMeasure P F atTop I) (s : Set Ω) :
    TendstoInMeasure (P.restrict s) F atTop I := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) (fun _ => Measure.restrict_le_self _)

private theorem translate_limit {F : ℕ → Ω → ℝ} {I : Ω → ℝ}
    (h : TendstoInMeasure P F atTop I) (A : Ω → ℝ) :
    TendstoInMeasure P (fun j ω => A ω + F j ω) atTop (A + I) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  simpa only [Pi.add_apply, add_sub_add_left_eq_sub] using h

namespace Noise
variable {I : Ω → ℝ}

/-- On the event of total characteristic less than m, the compensated
part is the L² extension for the stopped integrand. -/
def Canonical (ξ : Noise d P) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ξ.admissible H ∧ ∀ m : ℕ, ∃ Z : Ω → ℝ, ξ.CompensatedL2 (ξ.small H m) Z ∧
    I =ᵐ[P.restrict (ξ.levelEvent H m)] ξ.largeDrift H + Z

theorem local_limit (hH : ξ.Predictable H) (ha : ξ.admissible H) (m : ℕ)
    {Z : Ω → ℝ} (hZ : ξ.CompensatedL2 (ξ.small H m) Z) :
    TendstoInMeasure (P.restrict (ξ.levelEvent H m)) (ξ.approx H)
      atTop (ξ.largeDrift H + Z) := by
  have h := hZ.converges (small_predictable hH ha m) (small_finite hH ha m)
  exact (translate_limit (restrict_limit h (ξ.levelEvent H m)) (ξ.largeDrift H)).congr
    (fun j => (approx_split hH ha m j).mono fun _ e => e.symm) (EventuallyEq.refl _ _)

/-- No global first or second moment of the integrand is needed. -/
theorem integral_exists_measurable (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ∃ I, AEMeasurable I P ∧ ξ.IsIntegral H I := by
  let _ := ξ.isProbability
  obtain ⟨I, hI, hi⟩ := patch_limit (levelEvent_meas hH) (levelEvent_cover ha)
    (approx_meas hH ha) (fun m => by
      obtain ⟨Z, hZ⟩ := exists_compensated (small_predictable hH ha m) (small_finite hH ha m)
      exact ⟨_, local_limit hH ha m hZ⟩)
  exact ⟨I, hI, ha, hi⟩

theorem integral_exists (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    ∃ I, ξ.IsIntegral H I := by
  obtain ⟨I, _, h⟩ := integral_exists_measurable hH ha
  exact ⟨I,h⟩

theorem integral_iff_canonical (hH : ξ.Predictable H) :
    ξ.IsIntegral H I ↔ ξ.Canonical H I := by
  let _ := ξ.isProbability
  constructor
  · rintro ⟨ha,hi⟩
    refine ⟨ha, fun m => ?_⟩
    obtain ⟨Z, hZ⟩ := exists_compensated (small_predictable hH ha m) (small_finite hH ha m)
    exact ⟨Z, hZ, tendstoInMeasure_ae_unique (restrict_limit hi _) (local_limit hH ha m hZ)⟩
  · rintro ⟨ha,hZ⟩
    refine ⟨ha,patch_limit_given (levelEvent_meas hH) (levelEvent_cover ha) (fun m => ?_)⟩
    obtain ⟨Z, hz, he⟩ := hZ m
    exact (local_limit hH ha m hz).congr (fun _ => EventuallyEq.refl _ _) he.symm

end Noise

end LevyIntegration
