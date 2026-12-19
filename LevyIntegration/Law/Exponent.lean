module

public import LevyIntegration.Law.Deterministic

@[expose] public section

/-!
# Lévy–Khintchine formula for the Lévy basis

On any deterministic space-time set of finite measure the characteristic
function is the exponential of its measure times the unit exponent.
-/

open MeasureTheory Filter Set Complex
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {D : Set (ST d)} {Y : Ω → ℝ}

/-- Unit characteristic exponent with Lévy triplet (b,0,ν). -/
def exponent (ξ : Noise d P) (u : ℝ) : ℂ :=
  ↑(ξ.b * u) * I + ∫ z, jumpTerm u z ∂ξ.ν

theorem exponent_integrable (ξ : Noise d P) (u : ℝ) :
    Integrable (jumpTerm u) ξ.ν :=
  jumpTerm_integrable measurable_id ξ.levy u

theorem BasisValue.levy_khintchine (hi : ξ.BasisValue (Prod.fst ⁻¹' D) Y)
    (hm : MeasurableSet D) (hf : base d D ≠ ∞) (u : ℝ) :
    (∫ ω, phase u (Y ω) ∂P) = exp ((base d).real D • ξ.exponent u) := by
  let _ := ξ.sigmaFinite
  let f := D.indicator (fun _ => (1:ℝ))
  have hF : Measurable f := measurable_const.indicator hm
  have hI : ξ.IsIntegral (deterministic f) Y :=
    (basis_deterministic_iff hm hf).mp hi
  have hd : (∫ y, ξ.drift (f y) ∂base d) = (base d).real D * ξ.b := by
    have he : (fun y => ξ.drift (f y)) = D.indicator (fun _ => ξ.b) := by
      funext y
      by_cases hy : y ∈ D <;> simp [drift,f,hy,show χ 0 = 0 by simp [χ]]
    rw [he,integral_indicator hm,setIntegral_const,smul_eq_mul]
  have hj : (∫ z, jumpTerm u (f z.1 * z.2) ∂ξ.intensity) =
      (base d).real D • ∫ z, jumpTerm u z ∂ξ.ν := by
    have he : (fun z : ST d × ℝ => jumpTerm u (f z.1 * z.2)) =
        fun z => f z.1 • jumpTerm u z.2 := by
      funext z
      by_cases hz : z.1 ∈ D <;> simp [f,hz]
    rw [he,intensity,integral_prod_smul f (jumpTerm u)]
    simp [f,integral_indicator hm]
  rw [hI.phase_deterministic hF,hd,hj,exponent,smul_add]
  simp only [real_smul]
  congr 1
  push_cast
  ring

/-- Characteristic function of the law on the real line. -/
theorem BasisValue.charFun (hi : ξ.BasisValue (Prod.fst ⁻¹' D) Y)
    (hm : MeasurableSet D) (hf : base d D ≠ ∞) (u : ℝ) :
    MeasureTheory.charFun (P.map Y) u = exp ((base d).real D • ξ.exponent u) := by
  have hs := ξ.simpleField_set hm hf
  have hY := ((basis_iff_integral hs).mp hi).aemeasurable hs.1
  rw [charFun_apply,integral_map hY (by fun_prop)]
  simpa only [Real.inner_apply,phase] using hi.levy_khintchine hm hf u

end LevyIntegration.Noise
