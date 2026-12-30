module

public import LevyIntegration.DaniellCalculus.Atoms
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import LevyIntegration.Quadratic.Polarization

@[expose] public section

/-! # A common atomless clock for finitely many diffuse measures -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {x a : ℝ → ℝ} {s t : ℝ} {k : ℕ → ℕ}

variable {κ : Type*} [Fintype κ] (ν : κ → Measure ℝ)
    [∀ k, IsLocallyFiniteMeasure (ν k)] [∀ k, NullSingletonClass (ν k)]

omit [∀ k, IsLocallyFiniteMeasure (ν k)] in
theorem nullSingleton_sum : NullSingletonClass (Measure.sum ν) := by
  constructor
  intro r
  rw [Measure.sum_apply_of_countable]
  simp

def clockDensity (k : κ) (s : ℝ) : ℝ := ((ν k).rnDeriv (Measure.sum ν) s).toReal

omit [∀ k, NullSingletonClass (ν k)] in
theorem clockDensity_integrable (k : κ) (T : ℝ) :
    IntegrableOn (clockDensity ν k) (Icc 0 T) (Measure.sum ν) := by
  refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
  rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (Measure.le_sum ν k))]
  exact measure_Icc_lt_top.ne

omit [∀ k, NullSingletonClass (ν k)] in
theorem clockDensity_integral (k : κ) (U : Set ℝ) :
    (∫ r in U, clockDensity ν k r ∂Measure.sum ν) = (ν k).real U := by
  exact (integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
    (ae_restrict_of_ae ((ν k).rnDeriv_lt_top (Measure.sum ν)))).trans
      (congrArg ENNReal.toReal (Measure.setLIntegral_rnDeriv
        (Measure.absolutelyContinuous_of_le (Measure.le_sum ν k)) U))

/-- A single clock and locally integrable matrix entries, valid for all horizons. -/
structure Bracket (ι : Type*) where
  clock : Measure ℝ
  atomless : NullSingletonClass clock
  density : ι → ι → ℝ → ℝ
  integrable : ∀ i j T, IntegrableOn (density i j) (Icc 0 T) clock

namespace Bracket

variable {ι : Type*}

def restrict (B : Bracket ι) (T : ℝ) : ContinuousBracket ι T :=
  ⟨B.clock,B.atomless,B.density,fun i j => B.integrable i j T⟩

instance : Inhabited (Bracket ι) :=
  ⟨⟨volume,inferInstance,fun _ _ _ => 0,fun _ _ _ => integrableOn_zero⟩⟩

variable [Fintype ι] (m : ι ⊕ (ι × ι) → Measure ℝ)
  [∀ k, IsLocallyFiniteMeasure (m k)] [∀ k, NullSingletonClass (m k)]

def polarize : Bracket ι where
  clock := Measure.sum m
  atomless := nullSingleton_sum m
  density i j r :=
    (clockDensity m (.inr (i,j)) r - clockDensity m (.inl i) r - clockDensity m (.inl j) r) / 2
  integrable i j T := (((clockDensity_integrable m (.inr (i,j)) T).sub
    (clockDensity_integrable m (.inl i) T)).sub (clockDensity_integrable m (.inl j) T)).div_const 2

theorem integral_polarize (i j : ι) (hs : 0 ≤ s) :
    (∫ r in Ioc s t, (polarize m).density i j r ∂(polarize m).clock) =
      ((m (.inr (i,j))).real (Ioc s t) - (m (.inl i)).real (Ioc s t) -
        (m (.inl j)).real (Ioc s t)) / 2 := by
  have hi (k) := (clockDensity_integrable m k t).mono_set
    ((Ioc_subset_Ioc hs le_rfl).trans Ioc_subset_Icc_self)
  have hij : Integrable (fun r => clockDensity m (.inr (i,j)) r - clockDensity m (.inl i) r)
      ((Measure.sum m).restrict (Ioc s t)) := (hi _).sub (hi _)
  simp only [polarize]
  rw [integral_div,integral_sub hij (hi _),integral_sub (hi _) (hi _),
    clockDensity_integral,clockDensity_integral,clockDensity_integral]

end Bracket

end LevyIntegration.Ito
