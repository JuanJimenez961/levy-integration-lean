module

public import LevyIntegration.Inhomogeneous.Joint

@[expose] public section

/-! # Conditional characteristic functions of inhomogeneous integrals -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ξ.ν}
open WithLp

variable {ι : Type*} {F : ι → ST d → ℝ} {U : ι → Ω → ℝ}
variable [Fintype ι] {s : ℝ≥0} {A : Set Ω}

/-- No restriction on overlap between the spatial or temporal supports. -/
theorem future_vector (hg : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i))
    (hf : ∀ i, Measurable (F i)) (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hA : MeasurableSet[ξ.F s] A) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (A ∩ (fun ω i => U i ω) ⁻¹' S) = P A * P ((fun ω i => U i ω) ⁻¹' S) := by
  choose M Z hm hz he using fun i => components (hg i) (hf i)
  have hj (i) : Measurable[ξ.futurePoints s] (fun ω => L.driftValue (F i) + M i ω) := by
    have h := (hm i).future_measurable (s := s) (L.transformed_meas (hf i)) (fun a ha hb => by
      simp [transformed,hs i a.1 ha hb])
    exact h.const_add _
  exact future_sum_vector hz (fun i => L.diffusion_meas.mul (hf i))
    (fun i y hy ht => by simp [hs i y hy ht]) hj he hA hS

theorem future_indep {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hg : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i)) (hf : ∀ i, Measurable (F i))
    (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0) (hx : Measurable[ξ.F s] X) :
    IndepFun X (fun ω i => U i ω) P :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun _ _ hA hS =>
    future_vector hg hf hs (hx hA) hS

/-- Conditional Lévy–Khintchine formula with deterministic joint tests. -/
theorem phase_future (hg : ∀ i, (L.model W).IsIntegral (deterministic (F i)) (U i))
    (hf : ∀ i, Measurable (F i)) (hs : ∀ i y, 0 < y.1 → y.1 ≤ (s:ℝ) → F i y = 0)
    (hA : MeasurableSet[ξ.F s] A) (a : ι → ℝ) (u : ℝ) :
    (∫ ω in A, phase u (∑ i, a i * U i ω) ∂P) =
      P.real A • Complex.exp (L.logCharacteristic (fun y => ∑ i, a i * F i y) u) := by
  let Y := fun ω => ∑ i, a i * U i ω
  have h := weighted_sum hg a
  have hm : AEMeasurable Y P := h.measurable
  have he : (P.restrict A).map Y = P A • P.map Y := by
    ext E hE
    rw [Measure.map_apply_of_aemeasurable hm.restrict hE,
      Measure.restrict_apply' (ξ.F.le s _ hA),inter_comm,smul_apply,smul_eq_mul,
      Measure.map_apply_of_aemeasurable hm hE]
    have h' : Measurable (fun v : ι → ℝ => ∑ i, a i * v i) := by fun_prop
    exact future_vector hg hf hs hA (h' hE)
  rw [← charFun h (by fun_prop),charFun_apply]
  have h' : (∫ ω in A, phase u (Y ω) ∂P) = ∫ z, phase u z ∂(P.restrict A).map Y :=
    (integral_map hm.restrict (phase_continuous u).aestronglyMeasurable).symm
  rw [h',he,integral_smul_measure]
  simp [phase,measureReal_def,mul_comm,Y]

end LevyKernel
end LevyIntegration
