module

public import LevyIntegration.Characteristics.Matrix
public import LevyIntegration.Pair.Matrix

@[expose] public section

/-! # Characteristics of finite families of space–time Lévy integrals

Truncation is coordinatewise, χ(x) = x for |x| ≤ 1 and zero otherwise.
The drift is characterized through the local martingale after truncation,
the continuous bracket by raw grid limits and the jump compensator by
predictable tests. The underlying noise need not have finite variance.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
open ProbabilityTheory

structure TruncatedDecomposition (ξ : Noise d P) (X A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted ξ.F X
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  predictable : Measurable[ξ.F.predictable] (uncurry A)
  zero : ∀ ω, A 0 ω = 0
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)
  variation : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, BoundedVariationOn (fun t => A t ω) (Icc 0 T)
  compensated : ∃ L : ℝ≥0 → Ω → ℝ, Adapted ξ.F L ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t => L t ω) ∧ ∀ T : ℝ≥0,
      BoundedVariationOn (fun t => L t ω) (Icc 0 T) ∧
      HasSum (fun s : ℝ => above 0 (pathJump (fun u => X u ω) T s)) (L T ω)) ∧
    Locally (fun M => Martingale M ξ.F P) ξ.F (X - (A + L)) P

theorem driftPart_zero (ξ : Noise d P) (H : Field d Ω) (ω : Ω) :
    ξ.driftPart H 0 ω = 0 := by
  have he := congrFun (ξ.driftPart_eq H ω) 0
  simpa [realPath,cumulative] using he

theorem decomposition_of_local (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H)
    (had : Adapted ξ.F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hl : Adapted ξ.F (ξ.largePart H)) (hd : ∀ᵐ ω ∂P, IsCadlag (fun t => ξ.largePart H t ω))
    (hj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t)))
    (hm : Locally (fun M => Martingale M ξ.F P) ξ.F (ξ.martingalePart H X) P) :
    ξ.TruncatedDecomposition X (ξ.driftPart H) := by
  have hb := ha.finite_variation hp
  refine ⟨had,hc,driftPart_predictable hp,ξ.driftPart_zero H,ha.drift_continuous hp,
    hb.mono (fun _ h t => (h t).1),ξ.largePart H,hl,?_,hm⟩
  filter_upwards [hd,hb,largePart_hasSum hp ha hj] with ω h1 h2 h3
  exact ⟨h1,fun t => ⟨(h2 t).2,h3 t⟩⟩

theorem IsIntegralProcess.decomposition (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.TruncatedDecomposition X (ξ.driftPart H) :=
  decomposition_of_local hp hx.locally (hx.adapted hp) (hx.cadlag hp hr)
    (hx.large_adapted hp hr) (hx.large_cadlag hp hr) (hx.jumps hp hr)
    (hx.small_local_martingale hp hr)

theorem GaussianWhite.PairProcess.decomposition {W : ξ.GaussianWhite}
    (hx : W.PairProcess H G X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.TruncatedDecomposition X (ξ.driftPart H) := by
  obtain ⟨J,_,hj,hrj,_,_,_⟩ := hx.components_right hr
  exact decomposition_of_local hx.jumpField hj.locally hx.adapted (hx.cadlag hr)
    (hj.large_adapted hx.jumpField hrj) (hj.large_cadlag hx.jumpField hrj)
    (hx.jumps hr) (hx.local_square hr).left

theorem MixedBasis.IsProcess.decomposition {B : ξ.MixedBasis}
    (hx : B.IsProcess H X) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.TruncatedDecomposition X (ξ.driftPart H) :=
  (B.pair_process_iff.mp hx).decomposition hr

variable [Fintype ι]

structure HasCharacteristics (ξ : Noise d P) (V A : ι → ℝ≥0 → Ω → ℝ)
    (C : ι → ι → ℝ≥0 → Ω → ℝ) (M : Ω → Measure (ℝ≥0 × (ι → ℝ))) : Prop where
  drift : ∀ i, ξ.TruncatedDecomposition (V i) (A i)
  jumps : ξ.IsJumpCompensator V M
  predictable : ∀ i j, Measurable[ξ.F.predictable] (uncurry (C i j))
  zero : ∀ i j ω, C i j 0 ω = 0
  symmetric : ∀ i j, C i j = C j i
  regular : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => C i j t ω) ∧
    ∀ T : ℝ≥0, BoundedVariationOn (fun t => C i j t ω) (Icc 0 T)
  positive : ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a ≤ b → ∀ v : ι → ℝ,
    0 ≤ ∑ i, ∑ j, v i * v j * (C i j b ω - C i j a ω)
  covariation : ∀ T : ℝ, 0 < T → ∃ D : Ω → ContinuousBracket ι T,
    RawCovariationInMeasure P (vectorPath V) D ∧
    ∀ᵐ ω ∂P, ∀ i j, ∀ t ∈ Icc 0 T, (D ω).entry i j t = realPath (C i j) ω t

theorem characteristics (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.HasCharacteristics V (ξ.driftPart ∘ F) 0 (ξ.jumpCompensator F) := by
  refine ⟨fun i => (hv i).decomposition (hp i) (hr i),isJumpCompensator hp hv hr,
    fun _ _ => measurable_const,fun _ _ _ => rfl,fun _ _ => rfl,?_,?_,fun T hT =>
    ⟨_,rawCovariation hp hv hr hT,?_⟩⟩
  · intro i j
    exact ae_of_all _ fun ω => ⟨continuous_const,fun T => by simp [BoundedVariationOn,eVariationOn]⟩
  · simp
  · simp [zeroBracket,ContinuousBracket.entry,realPath]

namespace GaussianWhite

theorem pair_characteristics {W : ξ.GaussianWhite} {L : ι → Field d Ω}
    (hv : ∀ i, W.PairProcess (F i) (L i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.HasCharacteristics V (ξ.driftPart ∘ F) (fun i j => bracket (L i) (L j))
      (ξ.jumpCompensator F) := by
  have hp (i) := (hv i).gaussianField
  have he (i) := (hv i).finite.2
  refine ⟨fun i => (hv i).decomposition (hr i),
    isJumpCompensator_of_jumps (fun i => (hv i).jumpField) (pair_jumps hv hr),
    fun i j => bracket_predictable (hp i) (hp j),fun _ _ => bracket_zero _ _,
    ?_,fun i j => bracket_regular (hp i) (hp j) (he i) (he j),
    bracket_psd hp he,fun T hT => ⟨_,pair_rawCovariation hv hr hT,?_⟩⟩
  · intro i j
    funext t ω
    simp only [bracket,mul_comm]
  · filter_upwards [continuousBracket_spec hp he hT.le] with ω hω
    exact fun i j => (hω i j).2

end GaussianWhite

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

/-- All three characteristics, with the drift corrected at the transformed
truncation level and the continuous bracket formed from the scaled fields. -/
theorem characteristics (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    ξ.HasCharacteristics V (ξ.driftPart ∘ F)
      (fun i j => bracket (B.σ • F i) (B.σ • F j)) (ξ.jumpCompensator F) :=
  pair_characteristics (fun i => B.pair_process_iff.mp (hv i)) hr

end MixedBasis
end LevyIntegration.Noise
