module

public import LevyIntegration.Inhomogeneous.Data
public import LevyIntegration.Future.Basis
public import LevyIntegration.Gaussian.Scattering

@[expose] public section

/-! # Scalar Lévy–Khintchine formula for inhomogeneous characteristics -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise Noise.GaussianWhite

variable {d : ℕ} {ν : Measure ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ} {f g : ST d → ℝ}

namespace LevyKernel

variable {L : LevyKernel d ξ.ν}

def driftValue (L : LevyKernel d ν) (f : ST d → ℝ) :=
  ∫ y, L.corrected y (f y) ∂base d

theorem components (hi : (L.model W).IsIntegral (deterministic f) I) (hf : Measurable f) :
    ∃ M Z, ξ.MarkedJump (fun _ => L.transformed f) M ∧ W.Integral (deterministic (L.σ*f)) Z ∧
      I = (fun ω => L.driftValue f + M ω) + Z := by
  let _ := ξ.isProbability
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  change W.LocalIntegral (deterministic (L.σ*f)) Z at hz
  obtain ⟨ω,hω⟩ := hz.finite.exists
  have hu : fieldEnergy (deterministic (L.σ*f)) P ≠ ∞ := by
    rw [fieldEnergy]
    change (∫⁻ _ : Ω, ∫⁻ y, ‖(L.σ*f) y‖ₑ ^ (2:ℝ) ∂base d ∂P) ≠ ∞
    rw [lintegral_const,measure_univ,mul_one]
    exact hω
  have hp := ξ.deterministic_predictable (L.diffusion_meas.mul hf)
  refine ⟨fun ω => I ω - Z ω - L.driftValue f,Z,hm.congr ?_,
    (W.extension_iff hp hu).mp hz.extension,?_⟩
  · filter_upwards [he] with ω h
    change I ω = L.driftValue f + M ω + Z ω at h
    rw [h]
    ring
  funext ω
  simp only [Pi.add_apply]
  ring

theorem independent (hm : ξ.MarkedJump (fun _ => L.transformed f) I) (hf : Measurable f)
    (hz : W.Integral (deterministic (L.σ*f)) J) :
    IndepFun (fun ω => L.driftValue f + I ω) J P := by
  have he := hm.future_measurable (s := 0) (L.transformed_meas hf) (fun _ h h' =>
    (h.not_ge h').elim)
  have hx := independent_future (s := 0) (fun _ : Unit => hz)
    (fun _ => L.diffusion_meas.mul hf) (fun _ _ h h' => (h.not_ge h').elim)
    (he.const_add (L.driftValue f))
  exact hx.comp measurable_id (measurable_pi_apply ())

def logCharacteristic (L : LevyKernel d ν) (f : ST d → ℝ) (u : ℝ) : ℂ :=
  ↑(L.driftValue f*u) * Complex.I + (∫ z, jumpTerm u (L.transformed f z) ∂(base d).prod ν) +
    (-(↑(∫ y, (u * (L.σ y * f y))^2 ∂base d) : ℂ)/2)

theorem charFun (hi : (L.model W).IsIntegral (deterministic f) I) (hf : Measurable f) (u : ℝ) :
    MeasureTheory.charFun (P.map I) u = Complex.exp (L.logCharacteristic f u) := by
  let _ := ξ.isProbability
  obtain ⟨M,Z,hm,hz,rfl⟩ := components hi hf
  let Y := fun ω => L.driftValue f + M ω
  have my : AEMeasurable Y P := aemeasurable_const.add hm.measurable
  have mz := hz.memLp.aestronglyMeasurable.aemeasurable
  have he : MeasureTheory.charFun (P.map Y) u = ∫ ω, phase u (L.driftValue f + M ω) ∂P := by
    rw [charFun_apply,integral_map my (by fun_prop)]
    simp [Y,phase,mul_comm]
  have hu : W.Integral (deterministic (u • (L.σ*f))) (u • Z) := hz.smul u
  have hv : MeasureTheory.charFun (P.map Z) u = ∫ ω, phase 1 ((u • Z) ω) ∂P := by
    rw [charFun_apply,integral_map mz (by fun_prop)]
    simp [phase,mul_comm]
  change MeasureTheory.charFun (P.map (fun ω => Y ω + Z ω)) u = _
  have hind : IndepFun Y Z P := independent hm hf hz
  rw [hind.charFun_map_fun_add_eq_mul my mz,Pi.mul_apply,he,
    hm.phase_deterministic (L.transformed_meas hf),hv,
    hu.phase_deterministic (measurable_const.mul (L.diffusion_meas.mul hf)),← Complex.exp_add]
  rfl

end LevyKernel
end LevyIntegration
