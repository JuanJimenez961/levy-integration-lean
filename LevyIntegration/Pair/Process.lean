module

public import LevyIntegration.Pair.Integral

@[expose] public section

/-! # Paired integrals on bounded time intervals -/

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

structure PairProcess (W : ξ.GaussianWhite) (H G : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  jumpField : ξ.Predictable H
  gaussianField : ξ.Predictable G
  value : ∀ t, W.PairIntegral (upTo t H) (upTo t G) (X t)

theorem PairProcess.finite (hx : W.PairProcess H G X) :
    ξ.LocallyAdmissible H ∧ LocallyFiniteEnergy G P :=
  ⟨fun t => (hx.value t).finite.1,fun t => (hx.value t).finite.2⟩

theorem PairProcess.of_sum (hp : ξ.Predictable H) (hx : ξ.IsIntegralProcess H X)
    (hy : W.IsProcess G Y) : W.PairProcess H G (X+Y) :=
  ⟨hp,hy.predictable,fun t => ⟨_,_,⟨hp.upTo t,hx t⟩,hy.value t,rfl⟩⟩

theorem PairProcess.initial (hx : W.PairProcess H G X) : X 0 =ᵐ[P] 0 := by
  have h := hx.value 0
  rw [upTo_initial,upTo_initial] at h
  exact h.unique W.pair_zero

theorem PairProcess.unique (hx : W.PairProcess H G X) (hy : W.PairProcess H G Y) (t : ℝ≥0) :
    X t =ᵐ[P] Y t := (hx.value t).unique (hy.value t)

theorem PairProcess.congr (hx : W.PairProcess H G X) (he : ∀ t, X t =ᵐ[P] Y t) :
    W.PairProcess H G Y := ⟨hx.jumpField,hx.gaussianField,fun t => (hx.value t).congr (he t)⟩

theorem PairProcess.indistinguishable (hx : W.PairProcess H G X) (hy : W.PairProcess H G Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω :=
  rightContinuous_ae_eq (hx.unique hy) hr hs

theorem PairProcess.components (hx : W.PairProcess H G X) :
    ∃ U V, ξ.IsIntegralProcess H U ∧ W.IsProcess G V ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧ X = U+V := by
  obtain ⟨V,hv,_,_,hc⟩ := W.exists_continuous hx.gaussianField hx.finite.2
  obtain ⟨U,hu⟩ := integral_process_exists hx.jumpField hx.finite.1
  have he := hx.unique (of_sum hx.jumpField hu hv)
  refine ⟨X-V,V,fun t => ⟨(hu t).1,(hu t).2.congr_right ?_⟩,hv,hc,(sub_add_cancel _ _).symm⟩
  simpa only [Pi.add_apply,Pi.sub_apply,add_sub_cancel_right] using
    ((he t).symm.sub (EventuallyEq.refl (ae P) (V t)))

theorem PairProcess.adapted (hx : W.PairProcess H G X) : Adapted ξ.F X := by
  obtain ⟨U,V,hu,hv,_,rfl⟩ := hx.components
  exact fun t => (hu.adapted hx.jumpField t).add (hv.adapted t)

theorem PairProcess.stopped (hx : W.PairProcess H G X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ξ.F τ) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.PairProcess (stopAt τ H) (stopAt τ G) (stoppedProcess X τ) := by
  obtain ⟨U,V,hu,hv,hc,rfl⟩ := hx.components
  exact of_sum (hx.jumpField.stopAt hτ)
    (hu.stopped hx.jumpField hτ (rightContinuous_left hr (ae_of_all _ hc)))
    (hv.stopped hτ (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt))

theorem pair_process_criterion (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) :
    (∃ X, W.PairProcess H G X ∧ Adapted ξ.F X ∧ ∀ ω, IsCadlag (fun t => X t ω)) ↔
      ξ.LocallyAdmissible H ∧ LocallyFiniteEnergy G P := by
  refine ⟨fun ⟨_,hx,_⟩ => hx.finite,?_⟩
  rintro ⟨ha,he⟩
  obtain ⟨U,hu,_,hc⟩ := ha.exists_cadlag hp
  obtain ⟨V,hv,_,_,hd⟩ := W.exists_continuous hg he
  have hx := PairProcess.of_sum hp hu hv
  exact ⟨_,hx,hx.adapted,fun ω => (hc ω).add (hd ω).isCadlag⟩

theorem PairProcess.cadlag (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  obtain ⟨Y,hy,_,hc⟩ := (W.pair_process_criterion hx.jumpField hx.gaussianField).mpr hx.finite
  filter_upwards [hx.indistinguishable hy hr
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)] with ω hω
  simp only [hω]
  exact hc ω

end GaussianWhite

theorem MixedBasis.pair_process_iff (B : ξ.MixedBasis) :
    B.IsProcess H X ↔ B.white.PairProcess H (B.σ • H) X := by
  constructor
  · intro hx
    exact ⟨hx.predictable,hx.predictable.smul _,fun t =>
      by rw [MixedBasis.upTo_smul]; exact B.pair_iff.mp (hx.value t)⟩
  intro hx
  exact ⟨hx.jumpField,fun t => B.pair_iff.mpr
    (by rw [← MixedBasis.upTo_smul]; exact hx.value t)⟩

end LevyIntegration.Noise
