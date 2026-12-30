import LevyIntegration

/-! # A predictable Gaussian integrand outside the square-integrable domain

The initial σ-algebra contains a Poisson variable N of rate one, independent of the white noise.
On a finite space–time box, use the coefficient 1 / √P{N = n} on the event N = n.
Each event contributes the same positive amount to the expected energy. -/

open LevyIntegration Noise GaussianWhite Source.IndependentExtension
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace InfiniteExpectedEnergy

abbrev P := poissonMeasure 1

theorem positive (n : ℕ) : 0 < P.real {n} := poissonMeasure_real_singleton_pos n one_pos

def coefficient (n : ℕ) : ℝ := Real.sqrt (P.real {n})⁻¹

theorem atom_energy (n : ℕ) : ‖coefficient n‖ₑ ^ (2:ℝ) = (P {n})⁻¹ := by
  rw [coefficient,ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (inv_nonneg.mpr (positive n).le),
    ENNReal.ofReal_inv_of_pos (positive n),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def initial : Noise 1 P := by
  letI : (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℕ)).IsComplete P :=
    ⟨fun A _ _ => show MeasurableSet A from (Set.to_countable A).measurableSet⟩
  letI : (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℕ)).IsRightContinuous :=
    ⟨le_top⟩
  exact noJumps 1 P ⊤

abbrev box : Set (ST 1) := Ioc 0 1 ×ˢ Metric.ball 0 1

theorem box_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_ball

theorem box_volume : base 1 box = volume (Metric.ball (0:Space 1) 1) := by
  rw [box,base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_Ioc]
  simp

def F : LevyIntegration.Field 1 ℕ := (Prod.fst ⁻¹' box).indicator (intervalWeight 1 0 1 coefficient)

theorem predictable : initial.Predictable F := by
  have hm : Measurable[initial.F 0] coefficient :=
    show Measurable coefficient from measurable_of_countable _
  exact (intervalWeight_predictable hm 1).cell box_meas

theorem energy (n : ℕ) :
    pathEnergy F n = (P {n})⁻¹ * volume (Metric.ball (0:Space 1) 1) := by
  have he : (fun y => energyDensity F (y,n)) =
      box.indicator (fun _ => ‖coefficient n‖ₑ ^ (2:ℝ)) := by
    funext y
    by_cases h : y ∈ box
    · have ht : y.1 ∈ Ioc (0:ℝ) 1 := h.1
      simp [energyDensity,F,h,intervalWeight,ht]
    simp [energyDensity,F,h]
  unfold pathEnergy
  rw [he,lintegral_indicator box_meas,setLIntegral_const,box_volume,atom_energy]

theorem finite (n : ℕ) : pathEnergy F n ≠ ∞ := by
  have h : P {n} ≠ 0 := fun hn => by simpa [measureReal_def,hn] using positive n
  rw [energy]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h) measure_ball_lt_top.ne

theorem infinite : fieldEnergy F P = ∞ := by
  change (∫⁻ n, pathEnergy F n ∂P) = ∞
  have h (n : ℕ) : pathEnergy F n * P {n} = volume (Metric.ball (0:Space 1) 1) := by
    have hd : P {n} ≠ 0 := fun hn => by simpa [measureReal_def,hn] using positive n
    rw [energy,mul_right_comm,ENNReal.inv_mul_cancel hd (measure_ne_top P _),one_mul]
  rw [lintegral_countable']
  simp only [h,ENNReal.tsum_const]
  have hv : 0 < volume (Metric.ball (0:Space 1) 1) := Metric.measure_ball_pos _ _ one_pos
  simpa using ENNReal.top_mul hv.ne'

abbrev Q := probabilityMeasure 1 P
abbrev W := (isonormal initial).toGaussianWhite
abbrev H := liftField (P := P) F

theorem expected_energy : fieldEnergy H Q = ∞ :=
  ((preserving 1 P).lintegral_comp (measurable_pathEnergy predictable)).trans infinite

/-- There is a Daniell extension and a continuous local martingale on the
enlarged space even though the original L² operator cannot be applied. -/
theorem strict_example :
    (carrier initial).Predictable H ∧
    (∀ ω, pathEnergy H ω ≠ ∞) ∧ fieldEnergy H Q = ∞ ∧
    (¬ ∃ I, W.Integral H I) ∧
    (∃ I, W.rule.Extension H I ∧ ∀ J, W.rule.Extension H J → I =ᵐ[Q] J) ∧
    ∃ X, W.IsProcess H X ∧ (∀ ω, Continuous (fun t => X t ω)) ∧
      Locally (fun Y => Martingale Y (carrier initial).F Q) (carrier initial).F X Q := by
  have hp := lift_predictable initial predictable
  have hf : ∀ ω, pathEnergy H ω ≠ ∞ := fun ω => finite (projection 1 P ω)
  obtain ⟨I,hi⟩ := W.extension_of_finite_pathEnergy hp (ae_of_all _ hf)
  refine ⟨hp,hf,expected_energy,?_,⟨I,hi,fun _ hj => hi.unique hj hp⟩,
    (W.process_criterion hp).mpr ?_⟩
  · rintro ⟨J,hj⟩
    exact hj.energy expected_energy
  intro t
  refine ae_of_all _ fun ω => ne_top_of_le_ne_top (hf ω) (pathEnergy_mono ?_ ω)
  intro z
  rw [upTo]
  by_cases h : 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h, abs_zero]
  exact abs_nonneg _

#print axioms strict_example
end InfiniteExpectedEnergy
