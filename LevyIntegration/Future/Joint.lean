module

public import LevyIntegration.Future.Counts
public import LevyIntegration.Gaussian.Scattering
import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-! # The joint future law on the common filtration

Every Gaussian vector of future deterministic tests is independent of
both the past and the future Poisson measure together. The result uses
the continuous version of the Gaussian integral constructed in this library.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace GaussianWhite
variable {W : ξ.GaussianWhite} {f : ST d → ℝ} {Y : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

variable {ι : Type*} [Fintype ι] {F : ι → ST d → ℝ} {G : ι → Ω → ℝ}

private theorem linear_test (hg : ∀ i, W.Integral (deterministic (F i)) (G i))
    (hf : ∀ i, Measurable (F i)) (L : StrongDual ℝ (ι → ℝ)) :
    W.Integral (deterministic (fun y => L (fun i => F i y)))
      (fun ω => L (fun i => G i ω)) := by
  classical
  let c (i : ι) := L (Pi.single i 1)
  have he (x : ι → ℝ) : L x = ∑ i, c i * x i := by
    have h : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      ext k
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← h,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  simp_rw [he]
  exact Integral.sum_deterministic (f := fun i y => c i * F i y)
    (Y := fun i ω => c i * G i ω) (fun i => (hg i).smul (c i))
    (fun i => measurable_const.mul (hf i))

theorem future_vector_map (hg : ∀ i, W.Integral (deterministic (F i)) (G i))
    (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hA : MeasurableSet[ξ.F s] A) {E : Set Ω} (hE : MeasurableSet[ξ.futurePoints s] E) :
    (P.restrict (A ∩ E)).map (fun ω i => G i ω) =
      P (A ∩ E) • P.map (fun ω i => G i ω) := by
  let _ := ξ.isProbability
  let Z := fun ω i => G i ω
  have hz : AEMeasurable Z P :=
    AEMeasurable.of_eval fun i => (hg i).memLp.aestronglyMeasurable.aemeasurable
  let _ : IsFiniteMeasure (P (A ∩ E) • P.map Z) :=
    ⟨by rw [smul_apply,smul_eq_mul]; finiteness⟩
  apply Measure.ext_of_charFunDual
  funext L
  have hm : Continuous (fun v => Complex.exp (↑(L v) * Complex.I)) := by fun_prop
  have hf' : Measurable (fun y => L (fun i => F i y)) :=
    L.continuous.measurable.comp (Measurable.of_eval hf)
  have hs' (y : ST d) (hy : 0 < y.1) (ht : y.1 ≤ (s:ℝ)) : L (fun i => F i y) = 0 := by
    rw [show (fun i => F i y) = 0 from funext fun i => hs i y hy ht,map_zero]
  have h := (linear_test hg hf L).phase_future hf' hs' hA hE 1
  rw [charFunDual_apply,charFunDual_apply,integral_smul_measure,
    integral_map hz.restrict hm.aestronglyMeasurable,integral_map hz hm.aestronglyMeasurable]
  simpa only [phase,mul_one,measureReal_def,Z] using h

/-- Factorization for a past event, any event of the future Poisson measure
and an arbitrary event of a finite vector of deterministic Gaussian tests. -/
theorem joint_future (hg : ∀ i, W.Integral (deterministic (F i)) (G i))
    (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hA : MeasurableSet[ξ.F s] A) {E : Set Ω} (hE : MeasurableSet[ξ.futurePoints s] E)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (A ∩ E ∩ (fun ω i => G i ω) ⁻¹' S) =
      P A * P E * P ((fun ω i => G i ω) ⁻¹' S) := by
  have hz : AEMeasurable (fun ω i => G i ω) P :=
    AEMeasurable.of_eval fun i => (hg i).memLp.aestronglyMeasurable.aemeasurable
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ S) (future_vector_map hg hf hs hA hE)
  rw [Measure.map_apply_of_aemeasurable hz.restrict hS,
    Measure.restrict_apply' ((ξ.F.le _ _ hA).inter (ξ.futurePoints_le _ _ hE)),
    inter_comm,smul_apply,smul_eq_mul,past_futurePoints hA hE,
    Measure.map_apply_of_aemeasurable hz hS] at h
  exact h

theorem independent_future {α : Type*} [MeasurableSpace α] {Z : Ω → α}
    (hg : ∀ i, W.Integral (deterministic (F i)) (G i)) (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hz : Measurable[ξ.futurePoints s] Z) :
    IndepFun Z (fun ω i => G i ω) P := by
  let _ := ξ.isProbability
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A S hA hS
  simpa only [univ_inter,measure_univ,one_mul] using
    joint_future hg hf hs MeasurableSet.univ (hz hA) hS

end GaussianWhite
end LevyIntegration.Noise
