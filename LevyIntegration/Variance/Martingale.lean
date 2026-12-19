module

public import LevyIntegration.Variance.Covariance
public import LevyIntegration.Process.Adapted
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

/-!
# The finite variance integral process

The field may have infinite energy over the whole time axis. It suffices to
have finite expected energy on each bounded time interval. Testing the
increment on (s,t] against an event at s gives a predictable field. Its
integral has mean zero by signed compensation and mean-square approximation.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {I : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- Finite expected squared norm on every finite time interval. -/
def LocallySquareIntegrable (H : Field d Ω) (P : Measure Ω) : Prop :=
  ∀ t, fieldEnergy (upTo t H) P ≠ ∞

theorem White.mean_zero (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) (hi : ξ.IsIntegral H I) : (∫ ω, I ω ∂P) = 0 :=
  ((hw.integral_iff hH hE).mp hi).mean_zero hH.jump (hw.finite_energy hH hE)

theorem White.locally_admissible (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) : ξ.LocallyAdmissible H :=
  fun t => hw.admissible (hH.upTo t) (hE t)

theorem White.memLp_process (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  ((hw.integral_iff (hH.upTo t) (hE t)).mp (hX t)).memLp_two

private def testField (H : Field d Ω) (A : Set Ω) (s t : ℝ≥0) : Field d Ω :=
  {z : ST d × Ω | ((s : ℝ) < z.1.1 ∧ z.1.1 ≤ (t : ℝ)) ∧ z.2 ∈ A}.indicator H

private theorem predictable_test (hH : ξ.Predictable H) {A : Set Ω}
    {s : ℝ≥0} (hA : MeasurableSet[ξ.F s] A) (t : ℝ≥0) :
    ξ.Predictable (testField H A s t) := by
  refine ⟨hH.measurable.indicator ?_, ?_⟩
  · exact ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_fst.fst measurable_const)).inter
      ((ξ.F.le s A hA).preimage measurable_snd)
  · exact hH.predictable.indicator
      ((measurableSet_predictable_Ioc_prod (𝓕 := ξ.F) s t hA).preimage measurable_fst)

private theorem test_energy {A : Set Ω} {s t : ℝ≥0}
    (hE : LocallySquareIntegrable H P) : fieldEnergy (testField H A s t) P ≠ ∞ := by
  refine ne_top_of_le_ne_top (hE t) (lintegral_mono fun ω => lintegral_mono fun y => ?_)
  by_cases h : ((s : ℝ) < y.1 ∧ y.1 ≤ (t : ℝ)) ∧ ω ∈ A
  · have h' : 0 < y.1 ∧ y.1 ≤ (t : ℝ) := ⟨s.coe_nonneg.trans_lt h.1.1,h.1.2⟩
    simp [testField, upTo, indicator, h, h']
  · simp [testField, indicator,h,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)]

private theorem masked_increment (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ξ.F s] A) :
    ξ.IsIntegral (testField H A s t) (A.indicator (X t - X s)) := by
  have hp := predictable_test hH hA t
  have hf : fieldEnergy (testField H A s t) P ≠ ∞ := test_energy hE
  obtain ⟨J,hJ⟩ := integral_exists hp (hw.admissible hp hf)
  have hm := ξ.F.le s A hA
  have hsub := ξ.linear (hH.upTo t) (hH.upTo s) (hX t) (hX s)
  have h₁ : J =ᵐ[P.restrict A] X t - X s := by
    refine hJ.locality hsub hm ?_
    intro ω hω y
    have hst' : (s:ℝ) ≤ (t:ℝ) := hst
    have hs := s.coe_nonneg
    simp only [testField, upTo, Pi.sub_apply, indicator, mem_ofPred_eq, hω, and_true]
    split_ifs <;> grind
  have h₂ : J =ᵐ[P.restrict Aᶜ] 0 := by
    refine hJ.locality ξ.isIntegral_zero hm.compl ?_
    intro ω hω y
    simp [testField, indicator, show ω ∉ A from hω]
  have he : A.indicator (X t - X s) =ᵐ[P] J := by
    filter_upwards [(ae_restrict_iff' hm).mp h₁, (ae_restrict_iff' hm.compl).mp h₂]
      with ω h₃ h₄
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h,h₃ h]
    · rw [indicator_of_notMem h,h₄ h]
      rfl
  exact ⟨hJ.1, hJ.2.congr (fun _ => EventuallyEq.rfl) he.symm⟩

/-- Every increment integrates to zero on each event known at its left endpoint. -/
theorem White.setIntegral_increment (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ξ.F s] A) :
    (∫ ω in A, X t ω - X s ω ∂P) = 0 := by
  have h := hw.mean_zero (predictable_test hH hA t) (test_energy hE)
    (masked_increment hw hH hE hX hst hA)
  rw [integral_indicator (ξ.F.le s _ hA)] at h
  exact h

/-- The isometry on an arbitrary event in the past. The increment includes
jumps at t and excludes jumps at s. -/
theorem White.increment_isometry (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ξ.F s] A) :
    (∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ (2:ℝ) ∂P) = ξ.variance *
      ∫⁻ ω in A, ∫⁻ y in {y : ST d | (s:ℝ) < y.1 ∧ y.1 ≤ (t:ℝ)},
        ‖H (y,ω)‖ₑ ^ (2:ℝ) ∂base d ∂P := by
  have h := hw.energy_eq (predictable_test hH hA t) (test_energy hE)
    (masked_increment hw hH hE hX hst hA)
  have hm := ξ.F.le s _ hA
  have hr : MeasurableSet {y : ST d | (s:ℝ) < y.1 ∧ y.1 ≤ (t:ℝ)} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  rw [← lintegral_indicator hm, ← lintegral_indicator hm]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · exact lintegral_congr fun ω => by
      by_cases hω : ω ∈ A <;> simp [hω]
  · apply congrArg (ξ.variance * ·)
    unfold fieldEnergy
    apply lintegral_congr
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, ← lintegral_indicator hr]
      apply lintegral_congr
      intro y
      by_cases hy : (s:ℝ) < y.1 ∧ y.1 ≤ (t:ℝ)
      · simp [testField, indicator,hω,hy]
      · simp only [testField, indicator,mem_ofPred_eq,hω,and_true,ite_eq_right hy]
        simp
    · simp [testField,indicator,hω]


/-- The white stochastic integral is a square-integrable martingale. -/
theorem White.martingale (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X) :
    Martingale X ξ.F P := by
  let _ := ξ.isProbability
  have hi (t : ℝ≥0) : Integrable (X t) P :=
    (hw.memLp_process hH hE hX t).integrable (by norm_num)
  have ha := (hX.adapted hH).stronglyAdapted
  refine ⟨ha, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  have he := hw.setIntegral_increment hH hE hX hst hA
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn, sub_eq_zero] at he
  exact he.symm

/-- Existence requires no a priori choice of a process. -/
theorem White.exists_martingale (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) :
    ∃ X, ξ.IsIntegralProcess H X ∧ Martingale X ξ.F P ∧ ∀ t, MemLp (X t) 2 P := by
  obtain ⟨X,hX⟩ := integral_process_exists hH (hw.locally_admissible hH hE)
  exact ⟨X,hX,hw.martingale hH hE hX,hw.memLp_process hH hE hX⟩
/-- Accumulated conditional variance of the white integral. -/
def varianceProcess (ξ : Noise d P) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ξ.variance.toReal * ∫ y, upTo t H (y,ω) ^ 2 ∂base d

theorem Predictable.varianceProcess_adapted (hH : ξ.Predictable H) :
    Adapted ξ.F (ξ.varianceProcess H) := by
  intro t
  have hm := hH.measurable_upTo t
  let : MeasurableSpace Ω := ξ.F t
  exact measurable_const.mul (hm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_left'.measurable

theorem LocallySquareIntegrable.memLp_two (hE : LocallySquareIntegrable H P)
    (hH : ξ.Predictable H) (t : ℝ≥0) : MemLp (upTo t H) 2 ((base d).prod P) := by
  let _ := ξ.isProbability
  exact (fieldEnergy_ne_top_iff (hH.upTo t).measurable).mp (hE t)

theorem varianceProcess_integrable (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (t : ℝ≥0) :
    Integrable (ξ.varianceProcess H t) P := by
  let _ := ξ.isProbability
  exact (hE.memLp_two hH t).integrable_sq.integral_prod_right.const_mul _

private def indicatorSq (A : Set Ω) (G : Field d Ω) : Field d Ω :=
  {z : ST d × Ω | z.2 ∈ A}.indicator (fun z => G z ^ 2)

private theorem indicatorSq_integrable (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) {A : Set Ω} (hA : MeasurableSet A) (t : ℝ≥0) :
    Integrable (indicatorSq A (upTo t H)) ((base d).prod P) :=
  (hE.memLp_two hH t).integrable_sq.indicator (hA.preimage measurable_snd)

private theorem integral_varianceProcess (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) {A : Set Ω} (hA : MeasurableSet A) (t : ℝ≥0) :
    (∫ ω in A, ξ.varianceProcess H t ω ∂P) =
      ξ.variance.toReal * ∫ z, indicatorSq A (upTo t H) z ∂(base d).prod P := by
  let _ := ξ.isProbability
  rw [integral_prod_symm _ (indicatorSq_integrable hH hE hA t), ← integral_const_mul,
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : ω ∈ A <;> simp [indicatorSq, varianceProcess, indicator, h]

/-- Testing the product of a masked increment with the sum of the two
endpoints gives the martingale property for the compensated square. -/
theorem White.setIntegral_square (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ξ.F s] A) :
    (∫ ω in A, X t ω ^ 2 ∂P) - (∫ ω in A, X s ω ^ 2 ∂P) =
      (∫ ω in A, ξ.varianceProcess H t ω ∂P) - (∫ ω in A, ξ.varianceProcess H s ω ∂P) := by
  let _ := ξ.isProbability
  have hm := ξ.F.le s A hA
  have ht := hH.upTo t
  have hs := hH.upTo s
  have he : fieldEnergy (upTo t H + upTo s H) P ≠ ∞ :=
    (fieldEnergy_ne_top_iff (ht.add hs).measurable).mpr
      ((hE.memLp_two hH t).add (hE.memLp_two hH s))
  have hc := hw.covariance (predictable_test hH hA t) (ht.add hs) (test_energy hE) he
    (masked_increment hw hH hE hX hst hA) ((hX t).add (hX s) ht hs)
  rw [integral_varianceProcess hH hE hm, integral_varianceProcess hH hE hm, ← mul_sub,
    ← integral_sub (indicatorSq_integrable hH hE hm t) (indicatorSq_integrable hH hE hm s),
    ← integral_sub (hw.memLp_process hH hE hX t).integrable_sq.integrableOn
      (hw.memLp_process hH hE hX s).integrable_sq.integrableOn,
    ← integral_indicator hm]
  refine Eq.trans ?_ (Eq.trans hc ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    by_cases h : ω ∈ A
    · simp only [indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
      ring
    · simp [h]
  · apply congrArg (ξ.variance.toReal * ·)
    apply integral_congr_ae
    filter_upwards with z
    have hst' : (s:ℝ) ≤ (t:ℝ) := hst
    have hn := s.coe_nonneg
    simp only [indicatorSq,testField, upTo, Pi.add_apply, indicator, mem_ofPred_eq]
    split_ifs <;> first | ring1 | grind

/-- The square minus its integrated variance is a martingale. -/
theorem White.square_martingale (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : LocallySquareIntegrable H P) (hX : ξ.IsIntegralProcess H X) :
    Martingale (fun t ω => X t ω ^ 2 - ξ.varianceProcess H t ω) ξ.F P := by
  let _ := ξ.isProbability
  have hi := fun t => (hw.memLp_process hH hE hX t).integrable_sq
  have hv := varianceProcess_integrable hH hE
  have ha : StronglyAdapted ξ.F (fun t ω => X t ω ^ 2 - ξ.varianceProcess H t ω) :=
    fun t => (((hX.adapted hH t).pow_const (2:ℕ)).sub
      (hH.varianceProcess_adapted t)).stronglyMeasurable
  refine ⟨ha, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s)
    ((hi t).sub (hv t)) (fun _ _ _ => ((hi s).sub (hv s)).integrableOn)
    ?_ (ha s).aestronglyMeasurable
  intro A hA _
  rw [integral_sub (hi s).integrableOn (hv s).integrableOn,
    integral_sub (hi t).integrableOn (hv t).integrableOn]
  linarith only [hw.setIntegral_square hH hE hX hst hA]

end LevyIntegration.Noise
