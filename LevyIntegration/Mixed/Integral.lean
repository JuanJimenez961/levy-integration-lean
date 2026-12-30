module

public import LevyIntegration.Gaussian.MixedCriterion
public import LevyIntegration.Gaussian.LocalAlgebra

@[expose] public section

/-! # The full mixed integral

Put the Gaussian coefficient inside the white integrand. This includes
zero coefficient even for a field of infinite unscaled energy.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

/-- The exact integrability condition for the combined basis. -/
def Admissible (B : ξ.MixedBasis) (H : Field d Ω) : Prop :=
  ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) +
    ‖B.σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞

/-- A predictable integrand with its Daniell value. -/
structure IsIntegral (B : ξ.MixedBasis) (H : Field d Ω) (I : Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  extension : B.rule.Extension H I

theorem admissible_iff (B : ξ.MixedBasis) (hp : ξ.Predictable H) :
    B.Admissible H ↔ ξ.admissible H ∧ ∀ᵐ ω ∂P, pathEnergy (B.σ • H) ω ≠ ∞ := by
  unfold Admissible admissible
  rw [← eventually_and]
  refine eventually_congr (ae_of_all _ fun ω => ?_)
  have hm : Measurable (fun y => ξ.characteristic (H (y,ω))) :=
    ξ.measurable_characteristic.comp (hp.measurable.comp measurable_prodMk_right)
  rw [lintegral_add_left hm,ENNReal.add_ne_top]
  rfl

theorem IsIntegral.admissible (hi : B.IsIntegral H I) : B.Admissible H :=
  (B.daniell_criterion hi.predictable).mp ⟨I,hi.extension⟩

theorem exists_integral (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H) :
    ∃ I, B.IsIntegral H I := by
  obtain ⟨I,hi⟩ := B.exists_extension hp ha
  exact ⟨I,hp,hi⟩

theorem IsIntegral.unique (hi : B.IsIntegral H I) (hj : B.IsIntegral H J) : I =ᵐ[P] J :=
  hi.extension.unique hj.extension hi.predictable

theorem IsIntegral.congr (hi : B.IsIntegral H I) (he : I =ᵐ[P] J) : B.IsIntegral H J := by
  obtain ⟨F,K,hf,hk,hm,ht⟩ := hi.extension
  exact ⟨hi.predictable,F,K,hf,hk,hm,ht.congr_right he⟩

theorem of_components (hp : ξ.Predictable H) (hj : ξ.IsIntegral H J)
    (hg : B.white.LocalIntegral (B.σ • H) I) : B.IsIntegral H (J+I) := by
  refine ⟨hp,?_⟩
  change (B.white.mixedRule B.σ).Extension H (J+I)
  by_cases hz : B.σ = 0
  · rw [hz,B.white.mixed_zero_extension hp,extension_iff_integral hp]
    rw [hz,zero_smul] at hg
    have he := hg.unique B.white.integral_zero.localIntegral
    exact ⟨hj.1,hj.2.congr_right (by simpa using
      (EventuallyEq.refl (ae P) J).add he.symm)⟩
  have hi := hg.smul B.σ⁻¹
  rw [inv_smul_smul₀ hz] at hi
  refine (B.white.mixed_extension_iff B.σ hp hi.finite hj hi.extension).mpr ?_
  exact ae_of_all _ fun ω => by simp [mul_inv_cancel_left₀ hz]

/-- Decompose an arbitrary representative with pointwise equality by
absorbing the exceptional set into the choice of the jump representative. -/
theorem IsIntegral.components (hi : B.IsIntegral H I) :
    ∃ J K, ξ.IsIntegral H J ∧ B.white.LocalIntegral (B.σ • H) K ∧ I = J+K := by
  obtain ⟨ha,he⟩ := (B.admissible_iff hi.predictable).mp hi.admissible
  obtain ⟨U,hu⟩ := Noise.integral_exists hi.predictable ha
  obtain ⟨V,hv⟩ := B.white.exists_local (hi.predictable.smul B.σ) he
  have h := hi.unique (of_components hi.predictable hu hv)
  refine ⟨I-V,V,⟨hu.1,hu.2.congr_right ?_⟩,hv,(sub_add_cancel _ _).symm⟩
  simpa using (h.symm.sub (EventuallyEq.refl (ae P) V))

theorem IsIntegral.aemeasurable (hi : B.IsIntegral H I) : AEMeasurable I P := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.components
  exact (hu.aemeasurable hi.predictable).add hv.aemeasurable

theorem IsIntegral.congr_ae (hi : B.IsIntegral H I) (hj : B.IsIntegral G J)
    (he : H =ᵐ[(base d).prod P] G) : I =ᵐ[P] J := by
  let _ := ξ.isProbability
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.components
  obtain ⟨R,S,hr,hs,rfl⟩ := hj.components
  refine (hu.congr_ae hr hi.predictable hj.predictable he).add ?_
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, H (y,ω) = G (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  filter_upwards [h,hv.locality hs] with ω hω hloc
  exact hloc (hω.mono fun _ h => congrArg (B.σ * ·) h)

theorem integral_zero (B : ξ.MixedBasis) : B.IsIntegral 0 0 := by
  have h : B.white.LocalIntegral (B.σ • (0 : Field d Ω)) 0 := by
    rw [smul_zero]
    exact B.white.integral_zero.localIntegral
  simpa using of_components ξ.simpleField_zero.1 ξ.isIntegral_zero h

theorem IsIntegral.add (hi : B.IsIntegral H I) (hj : B.IsIntegral G J) :
    B.IsIntegral (H+G) (I+J) := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.components
  obtain ⟨R,S,hr,hs,rfl⟩ := hj.components
  have h := hv.add hs
  rw [← smul_add] at h
  rw [add_add_add_comm]
  exact of_components (hi.predictable.add hj.predictable) (hu.add hr hi.predictable hj.predictable) h

theorem IsIntegral.sub (hi : B.IsIntegral H I) (hj : B.IsIntegral G J) :
    B.IsIntegral (H-G) (I-J) := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.components
  obtain ⟨R,S,hr,hs,rfl⟩ := hj.components
  have h := hv.sub hs
  rw [← smul_sub] at h
  rw [show U+V-(R+S) = (U-R)+(V-S) by abel]
  exact of_components (hi.predictable.sub hj.predictable)
    (ξ.linear hi.predictable hj.predictable hu hr) h

theorem IsIntegral.smul (hi : B.IsIntegral H I) (c : ℝ) : B.IsIntegral (c • H) (c • I) := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.components
  rw [smul_add]
  apply of_components (hi.predictable.smul c) (hu.smul hi.predictable c)
  rw [smul_comm]
  exact hv.smul c

theorem IsIntegral.finset_sum {ι : Type*} {F : ι → Field d Ω} {K : ι → Ω → ℝ}
    (s : Finset ι) (h : ∀ i, B.IsIntegral (F i) (K i)) :
    B.IsIntegral (∑ i ∈ s, F i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.integral_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

end LevyIntegration.Noise.MixedBasis
