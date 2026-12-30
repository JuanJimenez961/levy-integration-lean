module

public import LevyIntegration.Calculus.Gradient
public import LevyIntegration.Calculus.Time

@[expose] public section

/-! # Stochastic change of variables with explicit bracket density -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] {f : (ι → ℝ) → ℝ}
variable {Z : ℝ≥0 → Ω → ℝ} {D : Ω → ι → ι → ℝ → ℝ}

theorem IntegralLaws.unique (L : ξ.IntegralLaws R) (hi : R H I) (hj : R H J) : I =ᵐ[P] J := by
  have h := L.locality hi hj MeasurableSet.univ (fun _ _ _ => rfl)
  rwa [Measure.restrict_univ] at h

theorem IntegralLaws.gradient_local (L : ξ.IntegralLaws R) (hp : ∀ i, ξ.Predictable (F i))
    (hx : ∀ i t, R (upTo t (F i)) (V i t)) (ha : ∀ i, Adapted ξ.F (V i))
    (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω))
    (hf : ContDiff ℝ 1 f) (t : ℝ≥0) :
    ∃ I, R (upTo t (gradientField V f F)) I := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with he|ht
  · subst t
    have h : upTo 0 (gradientField V f F) = 0 := by
      funext z
      unfold upTo
      apply indicator_of_notMem
      exact fun hz => (not_le.mpr hz.1) hz.2
    exact ⟨0,h.symm ▸ L.zero⟩
  obtain ⟨I,hi,_⟩ := L.gradient hp hx ha hc hf (T := t) ht
  rw [Real.toNNReal_coe] at hi
  exact ⟨I,hi⟩

omit m in
theorem realPath_right {ω : Ω} (hz : IsRightContinuous (fun s => Z s ω)) :
    IsRightContinuous (realPath Z ω) := fun t =>
  ((isRightContinuous_iff_continuousWithinAt_Ici.mp hz) t.toNNReal).comp
    (f := Real.toNNReal) continuous_real_toNNReal.continuousWithinAt
    (fun _ h => Real.toNNReal_mono (le_of_lt h))

variable [DecidableEq ι] {μ : Ω → Measure ℝ}

/-- A prescribed gradient limit gives the change of variables identity
on one horizon. The clock can depend on the sample. -/
theorem changeAt_of_sums [IsFiniteMeasure P] (hf : ContDiff ℝ 2 f)
    (hu : TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop (Z T.toNNReal))
    {C : Ω → ContinuousBracket ι T} (hr : RawCovariationInMeasure P (vectorPath V) C)
    (hv : ∀ ω, (C ω).clock = μ ω) (hd : ∀ᵐ ω ∂P, (C ω).density = D ω) :
    ∀ᵐ ω ∂P, HessianIntegrable (vectorPath V ω) f (D ω) T (μ ω) ∧
      ChangeOfVariables (vectorPath V ω) f (D ω) (realPath Z ω) T (μ ω) := by
  let w (i j : ι) (x : ι → ℝ) := hessian f x (Pi.single i 1) (Pi.single j 1)
  have hw (i j) : Continuous (w i j) :=
    ((continuous_hessian hf).clm_apply continuous_const).clm_apply continuous_const
  have he := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    hr.weighted.weighted_integrable i j (w i j) (hw i j)
  filter_upwards [hd,he,hr.weighted.ito hf hu] with ω hω hi' hs
  rw [hω,hv] at hi'
  refine ⟨hi',?_⟩
  unfold ContinuousBracket.contract ContinuousBracket.weighted at hs
  rw [hω,hv] at hs
  exact hs

/-- Extension to a single event for all horizons when the candidate
gradient integral has right-continuous paths. -/
theorem change_of_sums [IsFiniteMeasure P] (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω))
    (hf : ContDiff ℝ 2 f)
    (hu : ∀ T, 0 < T → TendstoInMeasure P
      (fun n ω => gradientSums T (vectorPath V ω) f n) atTop (Z T.toNNReal))
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω))
    (C : ∀ T : ℝ, Ω → ContinuousBracket ι T)
    (hr : ∀ T, 0 < T → RawCovariationInMeasure P (vectorPath V) (C T))
    (hv : ∀ T ω, (C T ω).clock = μ ω)
    (hd : ∀ T, 0 < T → ∀ᵐ ω ∂P, (C T ω).density = D ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → HessianIntegrable (vectorPath V ω) f (D ω) t (μ ω) ∧
      ChangeOfVariables (vectorPath V ω) f (D ω) (realPath Z ω) t (μ ω) := by
  have he (T : ℝ) : ∀ᵐ ω ∂P, 0 < T → HessianIntegrable (vectorPath V ω) f (D ω) T (μ ω) ∧
      ChangeOfVariables (vectorPath V ω) f (D ω) (realPath Z ω) T (μ ω) := by
    by_cases ht : 0 < T
    · exact (changeAt_of_sums hf (hu T ht) (hr T ht) (hv T) (hd T ht)).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (ht h).elim
  filter_upwards [hc,hzc,ae_all_iff.mpr fun n => he (TopologicalSpace.denseSeq ℝ n)] with ω h g e
  let _ : NullSingletonClass (μ ω) := (hv 0 ω) ▸ (C 0 ω).atomless
  exact fun _ ht => changeOfVariables_of_dense (vectorPath_cadlag h).isRightContinuous
    hf.continuous (realPath_right g) e ht

/-- The formula with a prescribed version of the gradient integral. -/
theorem IntegralLaws.changeAt (L : ξ.IntegralLaws R) (hp : ∀ i, ξ.Predictable (F i))
    (hx : ∀ i t, R (upTo t (F i)) (V i t)) (ha : ∀ i, Adapted ξ.F (V i))
    (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω))
    (hf : ContDiff ℝ 2 f) (hz : ∀ t, R (upTo t (gradientField V f F)) (Z t))
    {C : Ω → ContinuousBracket ι T} (hr : RawCovariationInMeasure P (vectorPath V) C)
    (hv : ∀ ω, (C ω).clock = μ ω) (hd : ∀ᵐ ω ∂P, (C ω).density = D ω) :
    ∀ᵐ ω ∂P, HessianIntegrable (vectorPath V ω) f (D ω) T (μ ω) ∧
      ChangeOfVariables (vectorPath V ω) f (D ω) (realPath Z ω) T (μ ω) := by
  obtain ⟨I,hi,hI⟩ := L.gradient hp hx ha hc (hf.of_le (by norm_num)) hr.positive
  have hu := hI.congr_right (L.unique hi (hz _))
  have := ξ.isProbability
  exact changeAt_of_sums hf hu hr hv hd

/-- The same identity holds on a common full-measure event for all
nonnegative times, including random observation times. -/
theorem IntegralLaws.changeOfVariables (L : ξ.IntegralLaws R) (hp : ∀ i, ξ.Predictable (F i))
    (hx : ∀ i t, R (upTo t (F i)) (V i t)) (ha : ∀ i, Adapted ξ.F (V i))
    (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω))
    (hf : ContDiff ℝ 2 f) (hz : ∀ t, R (upTo t (gradientField V f F)) (Z t))
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω))
    (C : ∀ T : ℝ, Ω → ContinuousBracket ι T)
    (hr : ∀ T, 0 < T → RawCovariationInMeasure P (vectorPath V) (C T))
    (hv : ∀ T ω, (C T ω).clock = μ ω)
    (hd : ∀ T, 0 < T → ∀ᵐ ω ∂P, (C T ω).density = D ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → HessianIntegrable (vectorPath V ω) f (D ω) t (μ ω) ∧
      ChangeOfVariables (vectorPath V ω) f (D ω) (realPath Z ω) t (μ ω) := by
  have := ξ.isProbability
  refine change_of_sums hc hf ?_ hzc C hr hv hd
  intro T hT
  obtain ⟨I,hi,hI⟩ := L.gradient hp hx ha hc (hf.of_le (by norm_num)) hT
  exact hI.congr_right (L.unique hi (hz _))

end LevyIntegration.Noise
