module

public import LevyIntegration.Mixed

@[expose] public section

/-! # Domination by a path-dependent finite multiple of an integrable field -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}

/-- The factor is independent of space and time. It need not be integrable. -/
def PathDominated (P : Measure Ω) (G H : Field d Ω) : Prop :=
  ∀ᵐ ω ∂P, ∃ c : ℝ, ∀ y, |G (y,ω)| ≤ c * |H (y,ω)|

theorem PathDominated.nat (h : PathDominated P G H) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ y, |G (y,ω)| ≤ |((n : ℝ) • H) (y,ω)| := by
  filter_upwards [h] with ω hω
  obtain ⟨c,hc⟩ := hω
  obtain ⟨n,hn⟩ := exists_nat_gt c
  refine ⟨n,fun y => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  exact (hc y).trans (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _))

theorem PathDominated.smul (h : PathDominated P G H) (a : ℝ) :
    PathDominated P (a • G) (a • H) := by
  filter_upwards [h] with ω hω
  obtain ⟨c,hc⟩ := hω
  refine ⟨c,fun y => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hc y) (abs_nonneg _)

theorem admissible.of_pathDominated (ha : ξ.admissible H) (hp : ξ.Predictable H)
    (h : PathDominated P G H) : ξ.admissible G := by
  filter_upwards [h.nat,ae_all_iff.mpr fun n : ℕ => admissible_smul hp ha (n:ℝ)] with ω hω hu
  obtain ⟨n,hn⟩ := hω
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h2 (hu n)) ?_
  rw [← lintegral_const_mul' _ _ h2]
  exact lintegral_mono fun y => ξ.characteristic_le_two_mul (hn y)

open GaussianWhite

theorem GaussianWhite.LocalIntegral.of_pathDominated {W : ξ.GaussianWhite}
    (hi : W.LocalIntegral H I) (h : PathDominated P G H) :
    ∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞ := by
  filter_upwards [h.nat,ae_all_iff.mpr fun n : ℕ => (hi.smul (n:ℝ)).finite] with ω hω hu
  obtain ⟨n,hn⟩ := hω
  refine ne_top_of_le_ne_top (hu n) (lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ (by norm_num))
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hn y)

namespace MixedBasis

variable {B : ξ.MixedBasis}

theorem Admissible.of_pathDominated (ha : B.Admissible H) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) (h : PathDominated P G H) : B.Admissible G := by
  obtain ⟨hu,hv⟩ := (B.admissible_iff hp).mp ha
  obtain ⟨_,hi⟩ := B.white.exists_local (hp.smul B.σ) hv
  exact (B.admissible_iff hg).mpr ⟨hu.of_pathDominated hp h,hi.of_pathDominated (h.smul B.σ)⟩

theorem IsIntegral.locality (hi : B.IsIntegral H I) (hj : B.IsIntegral G J)
    {A : Set Ω} (hA : MeasurableSet A) (he : ∀ ω ∈ A, ∀ y, H (y,ω) = G (y,ω)) :
    I =ᵐ[P.restrict A] J := by
  obtain ⟨U,V,hu,hv,rfl⟩ := hi.components
  obtain ⟨R,S,hr,hs,rfl⟩ := hj.components
  refine (hu.locality hr hA he).add ?_
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [hv.locality hs] with ω hω
  exact fun h => hω (ae_of_all _ fun y => congrArg (B.σ * ·) (he ω h y))

end MixedBasis
end LevyIntegration.Noise
