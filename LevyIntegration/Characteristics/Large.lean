module

public import LevyIntegration.Characteristics.Martingale

@[expose] public section

/-! # Truncation of observed jumps and the canonical decomposition -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open ProbabilityTheory

theorem sum_of_large_slices {μ : Measure (Mark d)} {R : Mark d → ℝ} {u : ℝ≥0 → ℝ}
    (hs : SimpleSample μ) (hω : ∀ t : ℝ≥0, 0 < t → Tendsto u (𝓝[<] t)
      (𝓝 (u t - sliceValue μ R t))) {b t : ℝ≥0} (ht : t ≤ b)
    (hu : IntegrableOn (fun a => above 0 (R a)) (markTime ⁻¹' Ioc 0 (b:ℝ)) μ) :
    HasSum (fun s : ℝ => above 0 (pathJump u t s)) (rawPath μ (fun a => above 0 (R a)) t) := by
  let g (s x : ℝ) := (Ioc 0 (t:ℝ)).indicator (fun _ => above 0 x) s
  have hv : Integrable (fun a => g (markTime a) (R a)) μ :=
    (integrable_indicator_iff (measurable_markTime measurableSet_Ioc)).mpr
      (hu.mono_set (preimage_mono (Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr ht))))
  rw [rawPath,← integral_indicator (measurable_markTime measurableSet_Ioc)]
  apply (hs.hasSum_slices R g (by simp [g,indicator,above]) hv).congr_fun
  intro s
  by_cases h : s ∈ Ioc 0 (t:ℝ)
  · let _ : (𝓝[<] s.toNNReal).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, Real.toNNReal_pos.mpr h.1⟩
    have hl := leftLim_eq_of_tendsto (hω s.toNNReal (Real.toNNReal_pos.mpr h.1))
    rw [Real.coe_toNNReal _ h.1.le] at hl
    simp only [pathJump,ite_eq_left h,hl,sub_sub_cancel,g,indicator_of_mem h]
  simp [pathJump,h,g,above]

theorem largePart_hasSum (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H)
    (hj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : ℝ => above 0 (pathJump (fun u => X u ω) t s)) (ξ.largePart H t ω) := by
  have he (n : ℕ) := (hp.upTo n).finite (ha n)
  filter_upwards [hj,ξ.ae_simpleSample,ae_all_iff.mpr he] with ω hω hs hi
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hu := ((hi n).2 0).1
  change Integrable (fun a => above 0 (jump (upTo n H) ω a)) (ξ.N ω) at hu
  rw [transform_upTo H _ (above 0) (by simp [above]),
    integrable_indicator_iff (measurable_markTime measurableSet_Ioc)] at hu
  rw [largePart_eq]
  exact sum_of_large_slices hs hω hn.le hu

namespace GaussianWhite

variable {W : ξ.GaussianWhite}

theorem PairProcess.components_right (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ J Z, ξ.IsIntegralProcess H J ∧ (∀ᵐ ω ∂P, IsRightContinuous (fun t => J t ω)) ∧
      W.IsProcess G Z ∧ (∀ ω, Continuous (fun t => Z t ω)) ∧ X = J + Z := by
  obtain ⟨J,Z,hj,hz,hc,rfl⟩ := hx.components
  exact ⟨J,Z,hj,rightContinuous_left hr (ae_of_all _ hc),hz,hc,rfl⟩

theorem PairProcess.canonical_decomposition (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ M Z, ξ.IsLocalMarkedIntegral (smallMark H) M ∧
      Locally (fun Y => Martingale Y ξ.F P) ξ.F M P ∧
      W.IsProcess G Z ∧ (∀ ω, Continuous (fun t => Z t ω)) ∧
      Locally (fun Y => Martingale Y ξ.F P) ξ.F Z P ∧
      X = ξ.driftPart H + ξ.largePart H + M + Z := by
  obtain ⟨J,Z,hj,hjr,hz,hc,rfl⟩ := hx.components_right hr
  exact ⟨_,Z,hj.small_local_marked hx.jumpField hjr,hj.small_local_martingale hx.jumpField hjr,
    hz,hc,hz.local_martingale (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt),
    congrArg (· + Z) (ξ.canonical_sum H J)⟩

end GaussianWhite

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem IsProcess.components_right (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ J Z, ξ.IsIntegralProcess H J ∧ (∀ᵐ ω ∂P, IsRightContinuous (fun t => J t ω)) ∧
      B.white.IsProcess (B.σ • H) Z ∧ (∀ ω, Continuous (fun t => Z t ω)) ∧ X = J + Z := by
  exact (B.pair_process_iff.mp hx).components_right hr

theorem IsProcess.canonical_decomposition (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ M Z, ξ.IsLocalMarkedIntegral (smallMark H) M ∧
      Locally (fun Y => Martingale Y ξ.F P) ξ.F M P ∧
      B.white.IsProcess (B.σ • H) Z ∧ (∀ ω, Continuous (fun t => Z t ω)) ∧
      Locally (fun Y => Martingale Y ξ.F P) ξ.F Z P ∧
      X = ξ.driftPart H + ξ.largePart H + M + Z := by
  exact (B.pair_process_iff.mp hx).canonical_decomposition hr

end MixedBasis
end LevyIntegration.Noise
