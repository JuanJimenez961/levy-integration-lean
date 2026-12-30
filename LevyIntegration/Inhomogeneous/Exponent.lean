module

public import LevyIntegration.Inhomogeneous.Law

@[expose] public section

/-! # Pointwise exponent and the correction for transformed jump sizes -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ν}

/-- Lévy–Khintchine exponent per unit of space–time volume. -/
def exponent (L : LevyKernel d ν) (y : ST d) (u : ℝ) : ℂ :=
  ↑(L.b y * u) * Complex.I + (∫ z, jumpTerm u (L.K (y,z)) ∂ν) +
    (-(↑((u * L.σ y)^2) : ℂ) / 2)

@[simp] theorem exponent_zero (L : LevyKernel d ν) (y : ST d) : L.exponent y 0 = 0 := by
  simp [exponent,jumpTerm,phase]

theorem jumpTerm_scale {g : ℝ → ℝ} (hm : Measurable g)
    (hν : (∫⁻ z, cutSquare (g z) ∂ν) ≠ ∞) (h u : ℝ) :
    (∫ z, jumpTerm (u*h) (g z) ∂ν) =
      (∫ z, jumpTerm u (h * g z) ∂ν) +
      ↑((∫ z, χ (h * g z) - h * χ (g z) ∂ν) * u) * Complex.I := by
  have hj : Integrable (fun z => jumpTerm u (h * g z)) ν :=
    jumpTerm_integrable (measurable_const.mul hm)
      (KernelModel.scaled_mark_finite (f := fun z => g z) hν h) u
  have hc : Integrable (fun z => χ (h * g z) - h * χ (g z)) ν :=
    KernelModel.correction_integrable_of_levy hm hν h
  rw [← integral_mul_const,← integral_complex_ofReal,← integral_mul_const]
  refine Eq.trans ?_ (integral_add hj ((hc.mul_const u).ofReal.mul_const Complex.I))
  apply integral_congr_ae
  filter_upwards with z
  have e : phase (u*h) (g z) = phase u (h * g z) := by
    unfold phase
    rw [show g z*(u*h) = h*g z*u by ring]
  simp only [jumpTerm,e,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem scaled_exponent (L : LevyKernel d ν)
    (y : ST d) (h u : ℝ) :
    L.exponent y (u*h) = ↑(L.corrected y h * u) * Complex.I +
      (∫ z, jumpTerm u (h * L.K (y,z)) ∂ν) +
      (-(↑((u * (L.σ y * h))^2) : ℂ) / 2) := by
  have hm : Measurable (fun z => L.K (y,z)) := L.mark_meas.comp measurable_prodMk_left
  have he := jumpTerm_scale hm (L.levy y) h u
  rw [exponent,corrected,he]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem IntegrableField.diffusion_memLp {L : LevyKernel d ν} [SigmaFinite ν]
    (hi : L.IntegrableField f) (hf : Measurable f) :
    MemLp (fun y => L.σ y * f y) 2 (base d) := by
  have he := ((L.components_iff hf).mp hi).2.2
  have hm : AEStronglyMeasurable (fun y => L.σ y * f y) (base d) :=
    (L.diffusion_meas.mul hf).aestronglyMeasurable
  rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat,lt_top_iff_ne_top]
  exact he

theorem IntegrableField.exponent_integral {L : LevyKernel d ν} [SigmaFinite ν]
    (hi : L.IntegrableField f) (hf : Measurable f) (u : ℝ) :
    Integrable (fun y => L.exponent y (u*f y)) (base d) ∧
      L.logCharacteristic f u = ∫ y, L.exponent y (u*f y) ∂base d := by
  have h := (L.components_iff hf).mp hi
  have hd : Integrable (fun y => (↑(L.corrected y (f y)*u) : ℂ) * Complex.I) (base d) :=
    (h.1.mul_const u).ofReal.mul_const _
  have hj := jumpTerm_integrable (L.transformed_meas hf) h.2.1 u
  have hj' : Integrable (fun y => ∫ z, jumpTerm u (f y * L.K (y,z)) ∂ν) (base d) :=
    hj.integral_prod_left
  have he : Integrable (fun y => (u * (L.σ y * f y))^2) (base d) := by
    simp only [mul_pow]
    exact ((hi.diffusion_memLp hf).integrable_sq.const_mul (u^2)).congr
      (ae_of_all _ fun _ => by simp [mul_pow])
  have hg : Integrable (fun y => -(↑((u * (L.σ y * f y))^2) : ℂ)/2) (base d) :=
    he.ofReal.neg.div_const _
  simp_rw [scaled_exponent]
  refine ⟨(hd.add hj').add hg,?_⟩
  have hdj : Integrable (fun y => (↑(L.corrected y (f y)*u) : ℂ) * Complex.I +
      ∫ z, jumpTerm u (f y * L.K (y,z)) ∂ν) (base d) := hd.add hj'
  rw [integral_add hdj hg,integral_add hd hj',integral_mul_const,integral_complex_ofReal,
    integral_mul_const,integral_div,integral_neg,integral_complex_ofReal,logCharacteristic,
    integral_prod _ hj]
  rfl

end LevyKernel
end LevyIntegration
