import LevyIntegration

/-! # Checks on the public Gaussian and mixed Daniell interfaces -/

open MeasureTheory Set Filter LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace GaussianAudit
open LevyIntegration.Noise
open LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : LevyIntegration.Field d Ω}

/-- The only noise input to the predictable isometry here is deterministic. -/
theorem constructed_isometry (D : ξ.Isonormal) (hp : ξ.Predictable H)
    (he : fieldEnergy H P ≠ ∞) :
    ∃ I, D.toGaussianWhite.rule.Extension H I ∧
      eLpNorm I 2 P = eLpNorm H 2 ((base d).prod P) := by
  obtain ⟨I,hi⟩ := D.toGaussianWhite.exists_integral hp he
  exact ⟨I,(D.toGaussianWhite.extension_iff hp he).mpr hi,hi.isometry⟩

/-- No assumption on the expectation of the random path energy. -/
theorem pathwise_domain (D : ξ.Isonormal) (hp : ξ.Predictable H) :
    (∃ I, D.toGaussianWhite.rule.Extension H I ∧
      ∀ J, D.toGaussianWhite.rule.Extension H J → I =ᵐ[P] J) ↔
    ∀ᵐ ω ∂P, (∫⁻ y, ‖H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ := by
  constructor
  · rintro ⟨I,hi,_⟩
    exact D.toGaussianWhite.finite_pathEnergy_of_extension hp hi
  · intro h
    obtain ⟨I,hi⟩ := D.toGaussianWhite.extension_of_finite_pathEnergy hp h
    exact ⟨I,hi,fun J hj => hi.unique hj hp⟩

/-- No energy assumption on the untransformed field. -/
theorem colored_domain (D : ξ.Isonormal) {κ : Space d → ℝ} (hk : Measurable κ)
    (hp : ξ.Predictable H) (hc : Convolvable κ H P) :
    (∃ I, D.toGaussianWhite.rule.Extension (color κ H) I ∧
      D.toGaussianWhite.LocalColoredIntegral κ H I) ↔
    ∀ᵐ ω ∂P, pathEnergy (color κ H) ω ≠ ∞ := by
  constructor
  · rintro ⟨_,_,hi⟩
    exact hi.value.finite
  · intro he
    obtain ⟨I,hi⟩ := D.toGaussianWhite.exists_local_colored hk hp hc he
    exact ⟨I,hi.extension,hi⟩

/-- Separate the zero-coefficient case in the *unscaled* energy test. -/
theorem mixed_domain (W : ξ.GaussianWhite) (σ : ℝ) (hp : ξ.Predictable H) :
    (∃ I, (W.mixedRule σ).Extension H I) ↔
    ξ.admissible H ∧ (σ = 0 ∨ ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) := by
  constructor
  · rintro ⟨I,hi⟩
    by_cases hz : σ = 0
    · subst σ
      exact ⟨((W.mixed_zero_extension hp).mp hi).admissible hp,Or.inl rfl⟩
    obtain ⟨ha,he⟩ := W.mixed_components hz hp hi.integrable
    exact ⟨ha,Or.inr he⟩
  · rintro ⟨ha,rfl|he⟩
    · obtain ⟨I,hi⟩ := extension_exists hp ha
      exact ⟨I,(W.mixed_zero_extension hp).mpr hi⟩
    exact W.exists_mixed σ hp ha he

theorem infinite_base (d : ℕ) : base d univ = ∞ := by
  unfold base
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioi,
    ENNReal.top_mul (NeZero.ne _)]

/-- Constant unit integrand on the whole space-time domain. This is
admissible for zero drift and no jumps, but its Gaussian energy is infinite. -/
theorem coefficient_boundary (W : ξ.GaussianWhite) (hb : ξ.b = 0) (hj : ξ.ν = 0) (σ : ℝ) :
    (∃ I, (W.mixedRule σ).Extension (fun _ => 1) I) ↔ σ = 0 := by
  let _ := ξ.isProbability
  have hp : ξ.Predictable (fun _ => 1) := ⟨measurable_const,measurable_const⟩
  have ha : ξ.admissible (fun _ => 1) := by
    simp [admissible,characteristic,drift,hb,hj,scaledMoment]
  rw [mixed_domain W σ hp, and_iff_right ha]
  simp [pathEnergy,energyDensity,infinite_base,ae_iff]

#print axioms constructed_isometry
#print axioms pathwise_domain
#print axioms colored_domain
#print axioms mixed_domain
#print axioms coefficient_boundary
end GaussianAudit
