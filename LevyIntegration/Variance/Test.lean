module

public import LevyIntegration.Variance.Covariance
public import LevyIntegration.Process.Stopping
public import LevyIntegration.Algebra.Deterministic

@[expose] public section

/-!
# White noise on deterministic tests

A spatial test φ determines a process by integration on (0,t]. Two
such processes have covariance equal to their common time length times
the spatial inner product, scaled by the variance of the noise.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {I J : Ω → ℝ} {f g : ST d → ℝ} {φ ψ : Space d → ℝ}

theorem deterministic_energy_eq [IsProbabilityMeasure P] (f : ST d → ℝ) :
    fieldEnergy (deterministic f) P = ∫⁻ z, ‖f z‖ₑ ^ (2:ℝ) ∂base d := by
  simp only [fieldEnergy, deterministic, lintegral_const, measure_univ, mul_one]

theorem deterministic_energy (ξ : Noise d P) (hf : MemLp f 2 (base d)) :
    fieldEnergy (deterministic f) P ≠ ∞ := by
  let _ := ξ.isProbability
  rw [deterministic_energy_eq, ← lt_top_iff_ne_top]
  simpa only [ENNReal.toReal_ofNat] using
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top

/-- The spatial and temporal inner product for deterministic tests. -/
theorem White.deterministic_covariance (hw : ξ.White) (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 (base d)) (hg₂ : MemLp g 2 (base d))
    (hi : ξ.IsIntegral (deterministic f) I) (hj : ξ.IsIntegral (deterministic g) J) :
    (∫ ω, I ω * J ω ∂P) = ξ.variance.toReal * ∫ z, f z * g z ∂base d := by
  let _ := ξ.isProbability
  rw [hw.covariance (ξ.deterministic_predictable hf) (ξ.deterministic_predictable hg)
    (ξ.deterministic_energy hf₂) (ξ.deterministic_energy hg₂) hi hj]
  have he := integral_fun_fst (μ := base d) (ν := P) (fun z => f z * g z)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, deterministic] using congrArg (ξ.variance.toReal * ·) he

/-- Spatial test functions are held constant in time. -/
def testField (φ : Space d → ℝ) : Field d Ω := fun z => φ z.1.2

theorem testField_predictable (ξ : Noise d P) (hp : Measurable φ) :
    ξ.Predictable (testField φ) :=
  ξ.deterministic_predictable (f := fun z => φ z.2) (hp.comp measurable_snd)

private def timed (t : ℝ≥0) (φ : Space d → ℝ) (z : ST d) : ℝ :=
  (Ioc 0 (t:ℝ)).indicator (fun _ => (1:ℝ)) z.1 * φ z.2

private theorem timed_meas (hp : Measurable φ) (t : ℝ≥0) : Measurable (timed t φ) :=
  ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
    (hp.comp measurable_snd)

omit [MeasurableSpace Ω] in
private theorem timed_test (t : ℝ≥0) (φ : Space d → ℝ) :
    upTo t (testField φ : Field d Ω) = deterministic (timed t φ) := by
  funext z
  by_cases hz : 0 < z.1.1 ∧ z.1.1 ≤ (t : ℝ) <;>
    simp [upTo, testField, deterministic, timed, indicator, hz]

private theorem timed_energy (hp : Measurable φ) (t : ℝ≥0) :
    (∫⁻ z, ‖timed t φ z‖ₑ ^ (2:ℝ) ∂base d) =
      (t:ℝ≥0∞) * ∫⁻ x, ‖φ x‖ₑ ^ (2:ℝ) := by
  let T := (Ioc 0 (t:ℝ)).indicator (fun _ => (1:ℝ≥0∞))
  have he (z : ST d) : ‖timed t φ z‖ₑ ^ (2:ℝ) = T z.1 * ‖φ z.2‖ₑ ^ (2:ℝ) := by
    by_cases hz : z.1 ∈ Ioc 0 (t:ℝ)
    · simp only [timed, T, indicator_of_mem hz, one_mul]
    · simp [timed, T, indicator_of_notMem hz]
  have ht : Measurable T := measurable_const.indicator measurableSet_Ioc
  simp_rw [he]
  rw [base, lintegral_prod_mul ht.aemeasurable (hp.eNorm.pow_const (2:ℝ)).aemeasurable]
  unfold T
  rw [lintegral_indicator_const measurableSet_Ioc, one_mul, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]

private theorem timed_mem (hp : Measurable φ) (hφ : MemLp φ 2) (t : ℝ≥0) :
    MemLp (timed t φ) 2 (base d) := by
  change eLpNorm (timed t φ) 2 (base d) < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (timed_meas hp t).aestronglyMeasurable, ENNReal.toReal_ofNat, timed_energy hp]
  apply ENNReal.mul_lt_top ENNReal.coe_lt_top
  simpa only [ENNReal.toReal_ofNat] using
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
      hφ.aestronglyMeasurable).mp hφ.eLpNorm_lt_top

theorem testField_energy (ξ : Noise d P) (hp : Measurable φ) (hφ : MemLp φ 2) (t : ℝ≥0) :
    fieldEnergy (upTo t (testField φ)) P ≠ ∞ := by
  rw [timed_test]
  exact ξ.deterministic_energy (timed_mem hp hφ t)

theorem White.test_process_exists (hw : ξ.White) (hp : Measurable φ) (hφ : MemLp φ 2) :
    ∃ X, ξ.IsIntegralProcess (testField φ) X :=
  integral_process_exists (ξ.testField_predictable hp) fun t =>
    hw.admissible ((ξ.testField_predictable hp).upTo t) (ξ.testField_energy hp hφ t)

private theorem timed_product (φ ψ : Space d → ℝ) (t s : ℝ≥0) :
    (∫ z, timed t φ z * timed s ψ z ∂base d) =
      min (t:ℝ) (s:ℝ) * ∫ x, φ x * ψ x := by
  let M := min (t:ℝ) (s:ℝ)
  let T := (Ioc 0 M).indicator (fun _ => (1:ℝ))
  have he (z : ST d) : timed t φ z * timed s ψ z = T z.1 * (φ z.2 * ψ z.2) := by
    have h : z.1 ∈ Ioc 0 M ↔ z.1 ∈ Ioc 0 (t:ℝ) ∧ z.1 ∈ Ioc 0 (s:ℝ) := by
      simp only [M, mem_Ioc, le_min_iff]
      tauto
    by_cases ht : z.1 ∈ Ioc 0 (t:ℝ) <;> by_cases hs : z.1 ∈ Ioc 0 (s:ℝ) <;>
      simp only [timed, T, indicator, h, ht, hs] <;> simp
  simp_rw [he]
  rw [base, integral_prod_mul T (fun x => φ x * ψ x)]
  unfold T
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (show 0 ≤ M from le_min t.prop s.prop),
    smul_eq_mul, mul_one]

/-- The common time interval contributes its length, even when the spatial
tests have overlapping supports or one of the times is zero. -/
theorem White.test_covariance (hw : ξ.White) (hp : Measurable φ) (hg : Measurable ψ)
    (hφ : MemLp φ 2) (hψ : MemLp ψ 2) {t s : ℝ≥0}
    (hi : ξ.IsIntegral (upTo t (testField φ)) I) (hj : ξ.IsIntegral (upTo s (testField ψ)) J) :
    (∫ ω, I ω * J ω ∂P) =
      ξ.variance.toReal * min (t:ℝ) (s:ℝ) * ∫ x, φ x * ψ x := by
  rw [timed_test] at hi hj
  rw [hw.deterministic_covariance (timed_meas hp t) (timed_meas hg s)
    (timed_mem hp hφ t) (timed_mem hg hψ s) hi hj, timed_product, mul_assoc]

/-- The test process has variance proportional to time and to the squared
spatial norm of the test function. -/
theorem White.test_variance (hw : ξ.White) (hp : Measurable φ) (hφ : MemLp φ 2) {t : ℝ≥0}
    (hi : ξ.IsIntegral (upTo t (testField φ)) I) :
    (∫ ω, I ω ^ 2 ∂P) = ξ.variance.toReal * (t:ℝ) * ∫ x, φ x ^ 2 := by
  simpa only [min_self, sq] using hw.test_covariance hp hp hφ hφ hi hi

/-- Covariance on arbitrary measurable sets of finite space-time measure. -/
theorem White.indicator_covariance (hw : ξ.White) {A B : Set (ST d)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : base d A ≠ ∞) (hb' : base d B ≠ ∞)
    (hi : ξ.IsIntegral (deterministic (A.indicator 1)) I)
    (hj : ξ.IsIntegral (deterministic (B.indicator 1)) J) :
    (∫ ω, I ω * J ω ∂P) = ξ.variance.toReal * (base d).real (A ∩ B) := by
  have hA : Measurable (A.indicator (1 : ST d → ℝ)) :=
    measurable_const.indicator ha
  have hB : Measurable (B.indicator (1 : ST d → ℝ)) :=
    measurable_const.indicator hb
  rw [hw.deterministic_covariance hA hB
    (memLp_indicator_const _ ha.nullMeasurableSet 1 (Or.inr ha'))
    (memLp_indicator_const _ hb.nullMeasurableSet 1 (Or.inr hb')) hi hj,
    ← integral_indicator_one (μ := base d) (ha.inter hb)]
  apply congrArg (ξ.variance.toReal * ·)
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ A <;> by_cases k : z ∈ B <;> simp [h,k]

/-- For the original Lévy basis itself the covariance is determined by
the space-time measure of the intersection. -/
theorem White.basis_covariance (hw : ξ.White) {A B : Set (ST d)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : base d A ≠ ∞) (hb' : base d B ≠ ∞)
    (hi : ξ.BasisValue (Prod.fst ⁻¹' A) I) (hj : ξ.BasisValue (Prod.fst ⁻¹' B) J) :
    (∫ ω, I ω * J ω ∂P) = ξ.variance.toReal * (base d).real (A ∩ B) :=
  hw.indicator_covariance ha hb ha' hb' ((basis_deterministic_iff ha ha').mp hi)
    ((basis_deterministic_iff hb hb').mp hj)

end LevyIntegration.Noise
