module

public import LevyIntegration.Future.Basis

@[expose] public section

/-! # Conditional law of mixed Lévy integrals after a deterministic time -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace MixedBasis

variable {B : ξ.MixedBasis}
variable {ι : Type*} [Fintype ι] {F : ι → ST d → ℝ} {G : ι → Ω → ℝ}

/-- No restriction on overlap between the spatial or temporal supports. -/
theorem IsIntegral.future_vector (hg : ∀ i, B.IsIntegral (deterministic (F i)) (G i))
    (hf : ∀ i, Measurable (F i)) (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hA : MeasurableSet[ξ.F s] A) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (A ∩ (fun ω i => G i ω) ⁻¹' S) = P A * P ((fun ω i => G i ω) ⁻¹' S) := by
  choose J Z hj hz _ he using fun i => deterministic_components (hg i) (hf i)
  have hm (i) := (hj i).future_measurable (hf i) (hs i)
  have hm' : Measurable[ξ.futurePoints s] (fun ω i => J i ω) := by
    let : MeasurableSpace Ω := ξ.futurePoints s
    exact Measurable.of_eval hm
  have hs' (i) (y) (h : 0 < y.1) (h' : y.1 ≤ (s:ℝ)) : (B.σ • F i) y = 0 := by
    simp [hs i y h h']
  have hp := GaussianWhite.joint_future_map hz (fun i => measurable_const.mul (hf i))
    hs' hm' hA
  let U := fun ω => (fun i => J i ω,fun i => Z i ω)
  let R := (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) ⁻¹' S
  have hR : MeasurableSet R := (measurable_fst.add measurable_snd) hS
  have hu : AEMeasurable U P :=
    (hm'.mono (ξ.futurePoints_le s) le_rfl).aemeasurable.prodMk
      (AEMeasurable.of_eval fun i => (hz i).memLp.aestronglyMeasurable.aemeasurable)
  have hr : U ⁻¹' R = (fun ω i => G i ω) ⁻¹' S := by
    simp only [he]
    rfl
  have h := congrArg (fun μ : Measure ((ι → ℝ) × (ι → ℝ)) => μ R) hp
  change (P.restrict A).map U R = (P A • P.map U) R at h
  rw [Measure.map_apply_of_aemeasurable hu.restrict hR,
    Measure.restrict_apply' (ξ.F.le s _ hA),inter_comm,smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable hu hR,hr] at h
  exact h

theorem IsIntegral.future_indep {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hg : ∀ i, B.IsIntegral (deterministic (F i)) (G i)) (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0) (hx : Measurable[ξ.F s] X) :
    IndepFun X (fun ω i => G i ω) P :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun _ _ hA hS =>
    IsIntegral.future_vector hg hf hs (hx hA) hS

/-- Conditional Lévy–Khintchine formula with deterministic joint tests. -/
theorem IsIntegral.phase_future (hg : ∀ i, B.IsIntegral (deterministic (F i)) (G i))
    (hf : ∀ i, Measurable (F i)) (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hA : MeasurableSet[ξ.F s] A) (a : ι → ℝ) (u : ℝ) :
    (∫ ω in A, phase u (∑ i, a i * G i ω) ∂P) =
      P.real A • Complex.exp (B.logCharacteristic (fun y => ∑ i, a i * F i y) u) := by
  let Y := fun ω => ∑ i, a i * G i ω
  have h := IsIntegral.weighted_sum hg a
  have hm : AEMeasurable Y P := h.aemeasurable
  have he : (P.restrict A).map Y = P A • P.map Y := by
    ext E hE
    rw [Measure.map_apply_of_aemeasurable hm.restrict hE,
      Measure.restrict_apply' (ξ.F.le s _ hA),inter_comm,smul_apply,smul_eq_mul,
      Measure.map_apply_of_aemeasurable hm hE]
    have h' : Measurable (fun v : ι → ℝ => ∑ i, a i * v i) := by fun_prop
    exact IsIntegral.future_vector hg hf hs hA (h' hE)
  rw [← h.charFun (by fun_prop),charFun_apply]
  have h' : (∫ ω in A, phase u (Y ω) ∂P) = ∫ z, phase u z ∂(P.restrict A).map Y :=
    (integral_map hm.restrict (phase_continuous u).aestronglyMeasurable).symm
  rw [h',he,integral_smul_measure]
  simp [phase,measureReal_def,mul_comm,Y]

end MixedBasis
end LevyIntegration.Noise
