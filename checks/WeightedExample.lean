module

public import LevyIntegration

@[expose] public section

/-! # Terminal weights can hide cancellation across time

The zero path passes all continuous state-weight tests with a scalar
density of −1 in the first half and +1 in the second. The raw interval
criterion detects the negative entry at the midpoint.
-/

open MeasureTheory Set Filter Function
open LevyIntegration.Ito
open scoped Topology
noncomputable section
namespace WeightedExample

/-- Signed density with zero total mass on the unit interval. -/
def density (s : ℝ) : ℝ :=
  (Ioc (1/2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s -
  (Ioc (0 : ℝ) (1/2)).indicator (fun _ => (1 : ℝ)) s

theorem piece_integrable (a b : ℝ) :
    Integrable ((Ioc a b).indicator (fun _ => (1 : ℝ))) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

/-- A candidate continuous bracket on the Lebesgue clock. -/
def candidate : ContinuousBracket Unit 1 where
  clock := volume
  atomless := inferInstance
  density _ _ := density
  integrable _ _ := ((piece_integrable (1/2) 1).sub (piece_integrable 0 (1/2))).integrableOn

private theorem entry_formula (t : ℝ) :
    candidate.entry () () t =
      max (min t 1 - max 0 (1/2)) 0 - max (min t (1/2) - max 0 0) 0 := by
  change (∫ s in Ioc 0 t, density s) = _
  unfold density
  rw [integral_sub (piece_integrable (1/2) 1).integrableOn (piece_integrable 0 (1/2)).integrableOn,
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, Ioc_inter_Ioc, setIntegral_const, setIntegral_const,
    Real.volume_real_Ioc, Real.volume_real_Ioc, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

theorem midpoint : candidate.entry () () (1/2) = -(1/2) := by
  rw [entry_formula]
  norm_num [max_def, min_def]

theorem terminal : candidate.entry () () 1 = 0 := by
  rw [entry_formula]
  norm_num [max_def, min_def]

/-- The constant zero path with one real coordinate. -/
def path : ℝ → Unit → ℝ := fun _ => 0

private theorem left_path (s : ℝ) : leftLim path s = 0 :=
  leftLim_eq_of_tendsto tendsto_const_nhds

/-- Every continuous state weight is constant on this path. -/
theorem passes_weights : HasCovariation path candidate := by
  refine ⟨zero_lt_one, continuous_const.isCadlag, ?_, ?_⟩
  · rintro ⟨⟩ ⟨⟩ w _
    simp only [left_path]
    exact ((candidate.integrable () ()).mono_set Ioc_subset_Icc_self).const_mul _
  · rintro ⟨⟩ ⟨⟩ w _
    have hw : candidate.weighted path () () w = 0 := by
      unfold ContinuousBracket.weighted
      simp only [left_path]
      rw [integral_const_mul]
      exact (congrArg (w 0 * ·) terminal).trans (mul_zero _)
    have hz : gridSum 1 path (coordinateProduct () () w) = fun _ => 0 := by
      funext n
      simp [gridSum, cellValue, coordinateProduct, path]
    rw [hw, hz]
    simp [jumpValue, coordinateProduct, left_path, path]

/-- The midpoint interval prevents this candidate from passing the raw test. -/
theorem fails_subsequence (k : ℕ → ℕ) : ¬ HasRawCovariationAlong path candidate k := by
  intro h
  have hl := h.intervals () () 0 (1/2) le_rfl (by norm_num) (by norm_num)
  have he : (∫ s in Ioc 0 (1/2), candidate.density () () s ∂candidate.clock) =
      -(1/2) := midpoint
  have hz : taggedSum 1 (cellValue 1 path (incrementProduct () ()))
      ((Ico 0 (1/2)).indicator (fun _ => 1)) = fun _ => 0 := by
    funext n
    simp [taggedSum, cellValue, incrementProduct, path]
  rw [he, hz] at hl
  simp only [Function.comp_def] at hl
  have hj : (∑' s : Ioc (0 : ℝ) 1, (Ioc (0 : ℝ) (1/2)).indicator
      (fun _ => jumpValue 1 path (incrementProduct () ()) s) (s : ℝ)) = 0 := by
    simp [jumpValue, incrementProduct, left_path, path]
  rw [hj, add_zero] at hl
  have bad : (0 : ℝ) = -(1/2) := tendsto_nhds_unique tendsto_const_nhds hl
  norm_num at bad

/-- The weighted predicate alone does not ensure nonnegative diagonal entries. -/
theorem weighted_with_negative_entry :
    HasCovariation path candidate ∧ candidate.entry () () (1/2) < 0 ∧
    ¬ HasRawCovariation path candidate :=
  ⟨passes_weights, by rw [midpoint]; norm_num, fun h => fails_subsequence id (h.along strictMono_id)⟩

/-- The same separation holds for the probability predicates. -/
theorem separates_probability_tests :
    CovariationInMeasure (Measure.dirac ()) (fun _ => path) (fun _ => candidate) ∧
    ¬ RawCovariationInMeasure (Measure.dirac ()) (fun _ => path) (fun _ => candidate) := by
  constructor
  · refine ⟨zero_lt_one, ae_of_all _ fun _ => passes_weights.cadlag,
      fun i j w hw => ae_of_all _ fun _ => passes_weights.weighted_integrable i j w hw, ?_⟩
    intro i j w hw
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => passes_weights.quadratic_limit i j w hw)
  · intro h
    obtain ⟨l,_,hl⟩ := h.extract strictMono_id
    obtain ⟨_,hω⟩ := hl.exists
    exact fails_subsequence (id ∘ l) hω

#print axioms weighted_with_negative_entry
#print axioms separates_probability_tests
end WeightedExample
