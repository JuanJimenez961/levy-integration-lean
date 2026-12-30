module

public import LevyIntegration.Gaussian.White

@[expose] public section

/-! # Reusing the predictable fields on a space with no jumps -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- A filtered probability space can carry the Gaussian theory with zero
jump data. No auxiliary random Poisson measure needs to be supplied. -/
def noJumps (d : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] : Noise d P where
  isProbability := inferInstance
  ν := 0
  b := 0
  sigmaFinite := inferInstance
  noZero := by simp
  levy := by simp [jumpMoment]
  F := F
  complete := inferInstance
  rightContinuous := inferInstance
  N _ := 0
  measurable := measurable_const
  positiveTimes := by simp
  adapted := by intros; exact measurable_const
  future := by
    intro s A _ n B _ _ _ _ k
    by_cases h : ∀ i, k i = 0
    · simp [h,poissonMeasure_singleton]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have he : {ω : Ω | ∀ j, (0 : Measure (ST d × ℝ)) (B j) = (k j : ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [mem_ofPred,mem_empty_iff_false,iff_false]
        exact fun hh => hi (by simpa using (hh i).symm)
      rw [he,inter_empty,measure_empty,Finset.prod_eq_zero (Finset.mem_univ i),mul_zero]
      simp [poissonMeasure_singleton,zero_pow hi]

variable {d : ℕ} {ξ : Noise d P} {W : ξ.GaussianWhite} {I : Ω → ℝ}

theorem GaussianWhite.Integral.pullout {s : ℝ≥0} {A : Set Ω} {H : Field d Ω}
    (hi : W.Integral H I) (ha : MeasurableSet[ξ.F s] A)
    (hs : ∀ z, z.1.1 ≤ (s:ℝ) → H z = 0)
    (hp : ξ.Predictable ((Prod.snd ⁻¹' A).indicator H)) :
    W.Integral ((Prod.snd ⁻¹' A).indicator H) (A.indicator I) := by
  obtain ⟨_,h,hh,he⟩ := hi
  have hm := ((Lp.memLp h.val).ae_eq hh.symm).indicator
    ((ξ.F.le s A ha).preimage (measurable_snd (α := ST d))).nullMeasurableSet
  let k : ξ.predictableL2 := ⟨hm.toLp _,_,hp,hm.coeFn_toLp.symm⟩
  have hzero : ∀ᵐ z ∂(base d).prod P, z.1.1 ≤ (s:ℝ) → h.val z = 0 :=
    hh.mono fun z hz hle => hz.symm.trans (hs z hle)
  have hk : ⇑k.val =ᵐ[(base d).prod P] (Prod.snd ⁻¹' A).indicator (⇑h.val) :=
    hm.coeFn_toLp.trans hh.indicator
  exact ⟨hp,k,hm.coeFn_toLp.symm,he.indicator.trans (W.pullout s A ha h k hzero hk).symm⟩

end LevyIntegration.Noise
