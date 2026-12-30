module

public import LevyIntegration.Calculus.FirstOrder
import all LevyIntegration.Gaussian.Mixed

@[expose] public section

/-! # Identification of the gradient integral with the Daniell integral -/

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

/-- Apply the derivative at the left limit to the vector of integrands. -/
def gradientField (V : ι → ℝ≥0 → Ω → ℝ) (f : (ι → ℝ) → ℝ) (F : ι → Field d Ω) :
    Field d Ω :=
  fun z => fderiv ℝ f (fun i => leftEval (V i) z.1.1.toNNReal z.2) (fun i => F i z)

variable [DecidableEq ι]

def derivativeEntry (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) :=
  fderiv ℝ f x (Pi.single i 1)

theorem derivativeEntry_continuous (hf : ContDiff ℝ 1 f) (i : ι) :
    Continuous (derivativeEntry f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem derivativeEntry_sum (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, derivativeEntry f i x * v i := by
  have he : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = fderiv ℝ f x (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := by rw [he]
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

omit m in
theorem gradientField_sum (V : ι → ℝ≥0 → Ω → ℝ) (f : (ι → ℝ) → ℝ) (F : ι → Field d Ω) :
    gradientField V f F = ∑ i, leftWeight d V (derivativeEntry f i) * F i := by
  funext z
  rw [gradientField,derivativeEntry_sum,Finset.sum_apply]
  rfl

omit m in
theorem gradientSums_eq (T : ℝ) (V : ι → ℝ≥0 → Ω → ℝ) (f : (ι → ℝ) → ℝ) (n : ℕ) :
    (fun ω => gradientSums T (vectorPath V ω) f n) =
      ∑ i, weightedSums T V (derivativeEntry f i) (V i) n := by
  funext ω
  simp only [gradientSums,gridSum,cellValue,derivativeEntry_sum,Finset.sum_apply,
    weightedSums,Pi.mul_apply,Pi.sub_apply]
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem Predictable.finset_sum (s : Finset ι) (hp : ∀ i, ξ.Predictable (F i)) :
    ξ.Predictable (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ξ.simpleField_zero.1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hp i).add ih

omit [DecidableEq ι] in
theorem gradientField_predictable (hp : ∀ i, ξ.Predictable (F i)) (ha : ∀ i, Adapted ξ.F (V i))
    (hf : ContDiff ℝ 1 f) : ξ.Predictable (gradientField V f F) := by
  classical
  rw [gradientField_sum]
  exact Predictable.finset_sum _ fun i =>
    (leftWeight_predictable ha (derivativeEntry_continuous hf i)).mul (hp i)

omit [DecidableEq ι] [Fintype ι] in
theorem limit_finset_sum {K : ι → ℕ → Ω → ℝ} {J : ι → Ω → ℝ}
    (s : Finset ι) (hk : ∀ i, TendstoInMeasure P (K i) atTop (J i)) :
    TendstoInMeasure P (fun n => ∑ i ∈ s, K i n) atTop (∑ i ∈ s, J i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,tendstoInMeasure_iff_norm]
    intro ε he
    simp [not_le.mpr he]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simpa only [one_mul,Pi.add_def] using GaussianWhite.probability_sum 1 (hk i) ih

omit [DecidableEq ι] in
theorem IntegralLaws.gradient (L : ξ.IntegralLaws R) (hp : ∀ i, ξ.Predictable (F i))
    (hx : ∀ i t, R (upTo t (F i)) (V i t)) (ha : ∀ i, Adapted ξ.F (V i))
    (hc : ∀ᵐ ω ∂P, ∀ i, IsCadlag (fun t => V i t ω))
    (hf : ContDiff ℝ 1 f) (hT : 0 < T) :
    ∃ I, R (upTo T.toNNReal (gradientField V f F)) I ∧
      TendstoInMeasure P (fun n ω => gradientSums T (vectorPath V ω) f n) atTop I := by
  classical
  choose J hj ht using fun i => L.firstOrder (hp i) (hx i) ha hc (derivativeEntry_continuous hf i) hT
  refine ⟨∑ i, J i,?_,?_⟩
  · have he : upTo T.toNNReal (gradientField V f F) =
        ∑ i, upTo T.toNNReal (leftWeight d V (derivativeEntry f i) * F i) := by
      rw [gradientField_sum]
      funext z
      simp only [upTo,indicator,Finset.sum_apply]
      split <;> simp
    rw [he]
    exact L.finset_sum _ hj
  · rw [funext (gradientSums_eq T V f)]
    exact limit_finset_sum _ ht

end LevyIntegration.Noise
