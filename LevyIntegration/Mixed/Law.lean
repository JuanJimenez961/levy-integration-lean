module

public import LevyIntegration.Mixed.Coupling

@[expose] public section

/-! # The mixed Lévy–Khintchine formula on the full deterministic domain -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

open ProbabilityTheory WithLp
variable {f g : ST d → ℝ} {X Y : Ω → ℝ}

theorem deterministic_components (hx : B.IsIntegral (deterministic f) X)
    (hf : Measurable f) :
    ∃ J Z, ξ.IsIntegral (deterministic f) J ∧
      B.white.Integral (deterministic (B.σ • f)) Z ∧ IndepFun J Z P ∧ X = J+Z := by
  let _ := ξ.isProbability
  obtain ⟨J,Z,hj,hz,rfl⟩ := hx.components
  have hg : Measurable (B.σ • f) := measurable_const.mul hf
  change B.white.LocalIntegral (deterministic (B.σ • f)) Z at hz
  obtain ⟨ω,hω⟩ := hz.finite.exists
  have he : fieldEnergy (deterministic (B.σ • f)) P ≠ ∞ := by
    rw [fieldEnergy]
    change (∫⁻ _ : Ω, ∫⁻ y, ‖(B.σ • f) y‖ₑ ^ (2:ℝ) ∂base d ∂P) ≠ ∞
    rw [lintegral_const,measure_univ,mul_one]
    exact hω
  exact ⟨J,Z,hj,(B.white.extension_iff hz.predictable he).mp hz.extension,
    B.independent_deterministic hf hg hj hz,rfl⟩

/-- The correction from the truncation of the transformed jumps is in
`ξ.drift`. The variance term uses the scaled test, including when `σ = 0`. -/
def logCharacteristic (B : ξ.MixedBasis) (f : ST d → ℝ) (u : ℝ) : ℂ :=
  ↑((∫ y, ξ.drift (f y) ∂base d)*u) * Complex.I +
    (∫ z, jumpTerm u (f z.1 * z.2) ∂ξ.intensity) +
    (-(↑(∫ y, (u * (B.σ * f y)) ^ 2 ∂base d) : ℂ) / 2)

theorem IsIntegral.charFun (hx : B.IsIntegral (deterministic f) X) (hf : Measurable f) (u : ℝ) :
    MeasureTheory.charFun (P.map X) u = Complex.exp (B.logCharacteristic f u) := by
  let _ := ξ.isProbability
  obtain ⟨J,Z,hj,hz,hi,rfl⟩ := deterministic_components hx hf
  have mj := hj.aemeasurable (ξ.deterministic_predictable hf)
  have mz := hz.memLp.aestronglyMeasurable.aemeasurable
  have he : MeasureTheory.charFun (P.map J) u = ∫ ω, phase u (J ω) ∂P := by
    rw [charFun_apply,integral_map mj (by fun_prop)]
    simp [phase,mul_comm]
  have hu : B.white.Integral (deterministic (u • (B.σ • f))) (u • Z) := hz.smul u
  have hv : MeasureTheory.charFun (P.map Z) u = ∫ ω, phase 1 ((u • Z) ω) ∂P := by
    rw [charFun_apply,integral_map mz (by fun_prop)]
    simp [phase,mul_comm]
  change MeasureTheory.charFun (P.map (fun ω => J ω + Z ω)) u = _
  rw [hi.charFun_map_fun_add_eq_mul mj mz,Pi.mul_apply,he,hj.phase_deterministic hf,hv,
    hu.phase_deterministic (measurable_const.mul (measurable_const.mul hf)),← Complex.exp_add]
  rfl

variable {ι : Type*} {F : ι → ST d → ℝ} {U : ι → Ω → ℝ}

theorem IsIntegral.weighted_sum [Fintype ι]
    (h : ∀ i, B.IsIntegral (deterministic (F i)) (U i)) (a : ι → ℝ) :
    B.IsIntegral (deterministic (fun y => ∑ i, a i * F i y))
      (fun ω => ∑ i, a i * U i ω) := by
  have he : deterministic (Ω := Ω) (fun y => ∑ i, a i * F i y) =
      ∑ i, a i • deterministic (F i) := by
    funext z
    simp [deterministic,Finset.sum_apply]
  rw [he]
  simpa only [Pi.smul_def,smul_eq_mul,Finset.sum_fn] using
    IsIntegral.finset_sum Finset.univ (fun i => (h i).smul (a i))

/-- The joint characteristic function. Supports are allowed to overlap. -/
theorem IsIntegral.charFun_pi [Fintype ι]
    (h : ∀ i, B.IsIntegral (deterministic (F i)) (U i)) (hm : ∀ i, Measurable (F i))
    (a : EuclideanSpace ℝ ι) :
    MeasureTheory.charFun (P.map (fun ω => toLp 2 (U · ω))) a =
      Complex.exp (B.logCharacteristic (fun y => ∑ i, a i * F i y) 1) := by
  have hu := fun i => (h i).aemeasurable
  have hx := IsIntegral.weighted_sum h a
  have hv : AEMeasurable (fun ω => toLp 2 (U · ω)) P := by fun_prop
  rw [← hx.charFun (by fun_prop),charFun_apply,charFun_apply,
    integral_map hv (by fun_prop),integral_map hx.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with ω
  simp [PiLp.inner_apply,mul_comm]

end LevyIntegration.Noise.MixedBasis
