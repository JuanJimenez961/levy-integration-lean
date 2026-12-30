module

public import LevyIntegration.Pair.Process

@[expose] public section

/-! # Versions of the jump and Gaussian fields -/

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

theorem LocalIntegral.congr_ae {I J : Ω → ℝ} (hi : W.LocalIntegral H I)
    (hj : W.LocalIntegral G J) (he : H =ᵐ[(base d).prod P] G) : I =ᵐ[P] J := by
  let _ := ξ.isProbability
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, H (y,ω) = G (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  filter_upwards [h,hi.locality hj] with ω hω hloc
  exact hloc hω

theorem PairIntegral.congr_ae (hi : W.PairIntegral H G I)
    (hj : W.PairIntegral H' G' J) (he : H =ᵐ[(base d).prod P] H')
    (hf : G =ᵐ[(base d).prod P] G') : I =ᵐ[P] J := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hi
  obtain ⟨_,_,hc,hd,rfl⟩ := hj
  exact (ha.2.congr_ae hc.2 ha.1 hc.1 he).add (hb.congr_ae hd hf)

theorem PairIntegral.replace (hi : W.PairIntegral H G I)
    (hp : ξ.Predictable H') (hg : ξ.Predictable G')
    (he : H =ᵐ[(base d).prod P] H') (hf : G =ᵐ[(base d).prod P] G') :
    W.PairIntegral H' G' I := by
  have := ξ.isProbability
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hl : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, H (y,ω) = H' (y,ω) ∧ G (y,ω) = G' (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae (he.and hf))
  have ha := hi.finite
  have h : ∃ J, W.PairIntegral H' G' J := by
    apply (W.pair_criterion hp hg).mpr
    constructor
    · filter_upwards [hl,ha.1] with ω hω hw
      exact (lintegral_congr_ae
        (hω.mono fun _ h => congrArg ξ.characteristic h.1.symm)).trans_ne hw
    · filter_upwards [hl,ha.2] with ω hω hw
      exact (lintegral_congr_ae
        (hω.mono fun _ h => congrArg (fun a : ℝ => ‖a‖ₑ ^ (2:ℝ)) h.2.symm)).trans_ne hw
  obtain ⟨J,hj⟩ := h
  exact hj.congr (hi.congr_ae hj he hf).symm

end GaussianWhite
end LevyIntegration.Noise
