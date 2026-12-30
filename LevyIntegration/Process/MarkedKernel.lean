module

public import LevyIntegration.Variance.Mean

@[expose] public section

/-! # Predictability and compensation of deterministic marked kernels -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {q : Mark d → ℝ} {M : Ω → ℝ}

/-- A deterministic measurable mark kernel is predictable. -/
theorem kernel_predictable (ξ : Noise d P) (hq : Measurable q) :
    ξ.RealPredictable (fun _ => q) := by
  refine ⟨hq.comp measurable_snd, ?_⟩
  rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)]
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hq.comp (((ht.prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd)

theorem kernel_first (h : Integrable q ξ.intensity) :
    (∫⁻ _ : Ω, ∫⁻ a, ‖q a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  rw [lintegral_const, measure_univ, mul_one]
  exact h.hasFiniteIntegral.ne

theorem kernel_second (h : MemLp q 2 ξ.intensity) :
    (∫⁻ _ : Ω, ∫⁻ a, ‖q a‖ₑ ^ (2 : ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  have he (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ‖x ^ 2‖ₑ := by rw [ENNReal.rpow_two, eNorm_pow]
  simp_rw [he]
  exact kernel_first h.integrable_sq

/-- Campbell's identity, including integrability of the raw sum. -/
theorem kernel_sample (hq : Measurable q) (hi : Integrable q ξ.intensity) :
    (∀ᵐ ω ∂P, Integrable q (ξ.N ω)) ∧
    Integrable (fun ω => ∫ a, q a ∂ξ.N ω) P ∧
    (∫ ω, ∫ a, q a ∂ξ.N ω ∂P) = ∫ a, q a ∂ξ.intensity := by
  let _ := ξ.isProbability
  have hp := ξ.kernel_predictable hq
  have hf := kernel_first hi
  obtain ⟨hc,he⟩ := centered_mean hp hf
  have hi' : Integrable (fun ω => ∫ a, q a ∂ξ.N ω) P := by
    exact (hc.add (integrable_const (∫ a, q a ∂ξ.intensity))).congr
      (ae_of_all _ fun ω => sub_add_cancel _ _)
  refine ⟨hp.integrable_sample hf, hi', ?_⟩
  unfold centered at he
  rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_eq_zero] at he
  exact he

theorem CompensatedL2.eq_centered {R : MarkField d Ω} (hM : ξ.CompensatedL2 R M)
    (hp : ξ.RealPredictable R) (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    M =ᵐ[P] ξ.centered R := by
  have hz := hM.2.2 hp hf
  simp [ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2 by norm_num)] at hz
  have hm := ((ξ.centered_aemeasurable hp hf).sub hM.1).eNorm.pow_const (2 : ℕ)
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hz] with ω hω
  by_contra h
  exact pow_ne_zero 2 (eNorm_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))) hω

theorem CompensatedL2.eq_centered_kernel (hM : ξ.CompensatedL2 (fun _ => q) M)
    (hq : Measurable q) (hi : Integrable q ξ.intensity) :
    M =ᵐ[P] ξ.centered (fun _ => q) :=
  hM.eq_centered (ξ.kernel_predictable hq) (kernel_first hi)

end LevyIntegration.Noise
