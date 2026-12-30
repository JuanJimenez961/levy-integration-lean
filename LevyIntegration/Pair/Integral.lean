module

public import LevyIntegration.Calculus.Change
public import LevyIntegration.Mixed.Process

@[expose] public section

/-! # Distinct integrands for the jump and Gaussian parts

This permits spatial coloring on either part of the noise. Two separate
Daniell extensions are used when the spatial transforms differ.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {H' G' : Field d Ω}
variable {W : ξ.GaussianWhite} {B : ξ.MixedBasis}

namespace GaussianWhite

/-- The first field multiplies the jump basis with its drift. The second
multiplies unit Gaussian white noise and includes any scale factor. -/
def PairIntegral (W : ξ.GaussianWhite) (H G : Field d Ω) (I : Ω → ℝ) : Prop :=
  ∃ J K, ξ.jumpIntegral H J ∧ W.LocalIntegral G K ∧ I = J + K

theorem pair_zero (W : ξ.GaussianWhite) : W.PairIntegral 0 0 0 :=
  ⟨0,0,ξ.jump_laws.zero,W.laws.zero,(zero_add _).symm⟩

theorem PairIntegral.predictable (hi : W.PairIntegral H G I) :
    ξ.Predictable H ∧ ξ.Predictable G := by
  obtain ⟨_,_,hj,hk,_⟩ := hi
  exact ⟨hj.1,hk.predictable⟩

theorem PairIntegral.finite (hi : W.PairIntegral H G I) :
    ξ.admissible H ∧ ∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞ := by
  obtain ⟨_,_,hj,hk,_⟩ := hi
  exact ⟨hj.2.1,hk.finite⟩

theorem pair_daniell_iff (W : ξ.GaussianWhite) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    W.PairIntegral H G I ↔ ∃ J K, ξ.Extension H J ∧ W.rule.Extension G K ∧ I = J+K := by
  simp only [PairIntegral,jumpIntegral,extension_iff_integral hp,W.daniell_iff_local hg,hp,true_and]

theorem pair_criterion (W : ξ.GaussianWhite) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    (∃ I, W.PairIntegral H G I) ↔ ξ.admissible H ∧ ∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞ := by
  refine ⟨fun ⟨_,hi⟩ => hi.finite,?_⟩
  rintro ⟨ha,he⟩
  obtain ⟨J,hj⟩ := Noise.integral_exists hp ha
  obtain ⟨K,hk⟩ := W.exists_local hg he
  exact ⟨_,J,K,⟨hp,hj⟩,hk,rfl⟩

theorem PairIntegral.unique (hi : W.PairIntegral H G I) (hj : W.PairIntegral H G J) :
    I =ᵐ[P] J := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hi
  obtain ⟨_,_,hc,hd,rfl⟩ := hj
  exact (ξ.jump_laws.unique ha hc).add (hb.unique hd)

theorem PairIntegral.aemeasurable (hi : W.PairIntegral H G I) : AEMeasurable I P := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hi
  exact (ξ.jump_laws.measurable ha).add hb.aemeasurable

theorem PairIntegral.congr (hi : W.PairIntegral H G I) (he : I =ᵐ[P] J) :
    W.PairIntegral H G J := by
  obtain ⟨U,V,ha,hb,rfl⟩ := hi
  refine ⟨J-V,V,ξ.jump_laws.congr ha ?_,hb,(sub_add_cancel _ _).symm⟩
  simpa only [add_sub_cancel_right] using he.sub (EventuallyEq.refl (ae P) V)

theorem PairIntegral.add (hi : W.PairIntegral H G I) (hj : W.PairIntegral H' G' J) :
    W.PairIntegral (H+H') (G+G') (I+J) := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hi
  obtain ⟨_,_,hc,hd,rfl⟩ := hj
  exact ⟨_,_,ξ.jump_laws.add ha hc,hb.add hd,add_add_add_comm _ _ _ _⟩

theorem PairIntegral.sub (hi : W.PairIntegral H G I) (hj : W.PairIntegral H' G' J) :
    W.PairIntegral (H-H') (G-G') (I-J) := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hi
  obtain ⟨_,_,hc,hd,rfl⟩ := hj
  refine ⟨_,_,ξ.jump_laws.sub ha hc,hb.sub hd,?_⟩
  abel

theorem PairIntegral.smul (hi : W.PairIntegral H G I) (c : ℝ) :
    W.PairIntegral (c • H) (c • G) (c • I) := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hi
  exact ⟨_,_,ξ.jump_laws.smul ha c,hb.smul c,smul_add _ _ _⟩

end GaussianWhite

theorem MixedBasis.pair_iff (B : ξ.MixedBasis) :
    B.IsIntegral H I ↔ B.white.PairIntegral H (B.σ • H) I := by
  constructor
  · intro hi
    obtain ⟨J,K,hj,hk,he⟩ := hi.components
    exact ⟨J,K,⟨hi.predictable,hj⟩,hk,he⟩
  rintro ⟨_,_,hj,hk,rfl⟩
  exact MixedBasis.of_components hj.1 hj.2 hk

end LevyIntegration.Noise
