module

public import LevyIntegration.Moments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
The data of a general pure-jump Lévy basis with deterministic drift b.
The law is expressed on disjoint sets of finite intensity in the future
of each deterministic time. No stable density or symmetry is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyIntegration

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev ST (d : ℕ) := ℝ × Space d
abbrev Field (d : ℕ) (Ω : Type*) := ST d × Ω → ℝ

/-- Lebesgue measure restricted to positive times, times Lebesgue measure in space. -/
noncomputable def base (d : ℕ) : Measure (ST d) :=
  (volume.restrict (Set.Ioi 0)).prod volume

instance (d : ℕ) : SigmaFinite (base d) := by
  unfold base
  infer_instance

/-- For sets with time coordinate greater than s, the joint count law
factors into Poisson probabilities times the probability of each event in F s.
This specifies the noise data, without constructing the stochastic integral. -/
structure Noise (d : ℕ) {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) where
  isProbability : IsProbabilityMeasure P
  ν : Measure ℝ
  b : ℝ
  sigmaFinite : SigmaFinite ν
  noZero : ν {0} = 0
  levy : LevyIntegration.jumpMoment ν 2 1 ≠ ∞
  F : Filtration ℝ≥0 m
  complete : F.IsComplete P
  rightContinuous : F.IsRightContinuous
  N : Ω → Measure (ST d × ℝ)
  measurable : Measurable N
  positiveTimes : ∀ᵐ ω ∂P, N ω {z | z.1.1 ≤ 0} = 0
  adapted : ∀ (s : ℝ≥0) (B : Set (ST d × ℝ)), MeasurableSet B →
    (∀ z ∈ B, z.1.1 ≤ (s : ℝ)) → Measurable[F s] (fun ω => N ω B)
  future : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[F s] A →
    ∀ (n : ℕ) (B : Fin n → Set (ST d × ℝ)), (∀ i, MeasurableSet (B i)) →
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, ∀ z ∈ B i, (s : ℝ) < z.1.1) →
    (∀ i, (base d).prod ν (B i) ≠ ∞) →
    ∀ k : Fin n → ℕ,
      P (A ∩ {ω | ∀ i, N ω (B i) = (k i : ℝ≥0∞)}) =
        P A * ∏ i, poissonMeasure (((base d).prod ν (B i)).toNNReal) {k i}

namespace Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- The deterministic intensity on time, space and marks. -/
noncomputable def intensity (Z : Noise d P) := (base d).prod Z.ν

instance (Z : Noise d P) : SigmaFinite Z.intensity := by
  let _ := Z.sigmaFinite
  unfold intensity
  infer_instance

/-- A jointly measurable representative on all real times, predictable on
nonnegative times in the product of the predictable and spatial σ-algebras.
The choice of values at negative times does not affect integrals against base d. -/
structure Predictable (Z : Noise d P) (u : Field d Ω) : Prop where
  measurable : Measurable u
  predictable : Measurable[Z.F.predictable.prod (borel (Space d))]
    (fun q : (ℝ≥0 × Ω) × Space d => u (((q.1.1 : ℝ), q.2), q.1.2))

/-- Single-set form of the finite-dimensional law. -/
theorem count_law (Z : Noise d P) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[Z.F s] A)
    {B : Set (ST d × ℝ)} (hB : MeasurableSet B) (hs : ∀ z ∈ B, (s : ℝ) < z.1.1)
    (hfin : Z.intensity B ≠ ∞) (k : ℕ) :
    P (A ∩ {ω | Z.N ω B = (k : ℝ≥0∞)}) = P A * poissonMeasure (Z.intensity B).toNNReal {k} := by
  have hl := Z.future s A hA 1 (fun _ => B) (fun _ => hB)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => hs) (fun _ => hfin) (fun _ => k)
  simpa only [Fin.forall_fin_one, Fin.prod_univ_one, intensity] using hl

/-- A fixed set of zero intensity in positive time has no points almost surely. -/
theorem zero_count (Z : Noise d P) {B : Set (ST d × ℝ)} (hB : MeasurableSet B)
    (hs : ∀ z ∈ B, 0 < z.1.1) (hzero : Z.intensity B = 0) :
    ∀ᵐ ω ∂P, Z.N ω B = 0 := by
  let _ := Z.isProbability
  have hm : Measurable fun ω => Z.N ω B := (Measure.measurable_coe hB).comp Z.measurable
  rw [ae_iff_prob_eq_one (hm.eq measurable_const)]
  have hl := Z.count_law 0 MeasurableSet.univ hB hs (by simp [hzero]) 0
  simpa [hzero, poissonMeasure_singleton] using hl

private lemma poisson_mass (r : ℝ≥0) : (∑' k : ℕ, poissonMeasure r {k}) = 1 := by
  simpa using (lintegral_countable' (μ := poissonMeasure r) (fun _ => (1 : ℝ≥0∞))).symm

private lemma poisson_shift (r : ℝ≥0) (k : ℕ) :
    (↑(k+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {k+1} =
      (r : ℝ≥0∞) * poissonMeasure r {k} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal (p := r),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private lemma poisson_mean (r : ℝ≥0) :
    (∑' k : ℕ, (k : ℝ≥0∞) * poissonMeasure r {k}) = r := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp_rw [poisson_shift, ENNReal.tsum_mul_left, poisson_mass]
  simp

/-- Compensation on the product of a past event and a deterministic future set. -/
theorem mean_count (Z : Noise d P) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[Z.F s] A)
    {B : Set (ST d × ℝ)} (hB : MeasurableSet B) (hs : ∀ z ∈ B, (s : ℝ) < z.1.1)
    (hfin : Z.intensity B ≠ ∞) :
    ∫⁻ ω in A, Z.N ω B ∂P = P A * Z.intensity B := by
  let _ := Z.isProbability
  let r := (Z.intensity B).toNNReal
  let D := fun k : ℕ => A ∩ {ω | Z.N ω B = (k : ℝ≥0∞)}
  have hp : ∀ k, P (D k) = P A * poissonMeasure r {k} := Z.count_law s hA hB hs hfin
  have hmeas : Measurable fun ω => Z.N ω B := (Measure.measurable_coe hB).comp Z.measurable
  have hm : ∀ k, MeasurableSet (D k) := fun _ =>
    (Z.F.le s _ hA).inter (measurableSet_eq_fun hmeas measurable_const)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hne (Nat.cast_injective (R := ℝ≥0∞) (hi.2.symm.trans hj.2))
  have hmass : P (⋃ k, D k) = P A := by
    rw [measure_iUnion hd hm]
    simp_rw [hp, ENNReal.tsum_mul_left, poisson_mass, mul_one]
  have he : (⋃ k, D k) =ᵐ[P] A :=
    ae_eq_of_subset_of_measure_ge (Set.iUnion_subset fun _ => Set.inter_subset_left)
      hmass.ge (MeasurableSet.iUnion hm).nullMeasurableSet (measure_ne_top P A)
  rw [← setLIntegral_congr he, lintegral_iUnion hm hd]
  have hc : ∀ k, (∫⁻ ω in D k, Z.N ω B ∂P) = P A * ((k : ℝ≥0∞) * poissonMeasure r {k}) := by
    intro k
    rw [setLIntegral_congr_fun (g := fun _ => (k : ℝ≥0∞)) (hm k) (fun _ hx => hx.2),
      setLIntegral_const, hp, mul_left_comm]
  simp_rw [hc, ENNReal.tsum_mul_left, poisson_mean]
  rw [ENNReal.coe_toNNReal hfin]

end Noise
end LevyIntegration
