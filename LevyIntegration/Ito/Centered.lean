module

public import LevyIntegration.Ito.Linear

@[expose] public section

/-! # Itô's formula in the notation of the marked integral process -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω}

theorem intensity_nonpositive_time (ξ : Noise d P) :
    ξ.intensity (markTime ⁻¹' Iic 0) = 0 := by
  let _ := ξ.sigmaFinite
  have he : markTime (d := d) ⁻¹' Iic 0 =
      (Iic 0 ×ˢ (univ : Set (Space d))) ×ˢ (univ : Set ℝ) := by
    ext a
    simp [markTime]
  rw [he, intensity, Measure.prod_prod, base, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Iic, disjoint_iff_inter_eq_empty.mp
      (show Disjoint (Iic (0:ℝ)) (Ioi 0) from Set.disjoint_left.mpr
        fun _ hl hr => not_lt_of_ge hl hr),
    measure_empty, zero_mul, zero_mul]

theorem RealPredictable.ito_centered (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 < T → ∀ V : WindowItoTest T,
      let X := fun t => ξ.centered (Noise.markUpTo t R)
      HasSum (fun s : ℝ => V.remainder s (leftEval X s.toNNReal ω)
        (sliceValue (ξ.N ω) (R ω) s))
        (V.v T (X T.toNNReal ω) - V.v 0 (X 0 ω) -
          (∫ s in Ioc 0 T, V.vs s (leftEval X s.toNNReal ω)) -
          ξ.centered (V.linear X R) ω) := by
  filter_upwards [hR.ito_finiteVariation hf, hR.integrable_sample hf,
    hR.integrable_path hf, ξ.positiveTimes] with ω h hs hi hz
  intro T hT V X
  have h0 : ξ.fvPath (R ω) ω 0 = 0 := by
    change ξ.N ω (markTime ⁻¹' Iic 0) = 0 at hz
    rw [fvPath, timePrimitive, timePrimitive, Measure.restrict_eq_zero.mpr hz,
      Measure.restrict_eq_zero.mpr ξ.intensity_nonpositive_time, integral_zero_measure, sub_self]
  have hx (s : ℝ) (hp : 0 ≤ s) : X s.toNNReal ω = ξ.fvPath (R ω) ω s := by
    dsimp only [X]
    rw [centered_path hi hs, Real.coe_toNNReal _ hp, h0, sub_zero]
  have hl (s : ℝ) (hp : 0 < s) : leftEval X s.toNNReal ω = ξ.fvLeft (R ω) ω s := by
    rw [leftEval_eq_of_tendsto (Real.toNNReal_pos.mpr hp)
      (show Tendsto (fun t => X t ω) _ (𝓝 (X s.toNNReal ω -
        sliceValue (ξ.N ω) (R ω) s.toNNReal)) from centered_left hi hs s.toNNReal),
      hx _ hp.le, Real.coe_toNNReal _ hp.le, ← fvPath_jump hi hs, sub_sub_cancel]
  have he : V.linear X R ω = ξ.itoLinear R V ω := by
    funext a
    by_cases ht : markTime a ∈ Ioc 0 T
    · simp only [WindowItoTest.linear, WindowItoTest.weight, leftMark, itoLinear,
        ite_eq_left ht, hl _ ht.1]
    · simp only [WindowItoTest.linear, WindowItoTest.weight, itoLinear, ite_eq_right ht, zero_mul]
  have ht : (∫ s in Ioc 0 T, V.vs s (leftEval X s.toNNReal ω)) =
      ∫ s in Ioc 0 T, V.vs s (ξ.fvLeft (R ω) ω s) :=
    setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hmem => by rw [hl s hmem.1])
  have hz' : X 0 ω = ξ.fvPath (R ω) ω 0 := by simpa using hx 0 le_rfl
  rw [hx _ hT.le, hz', ht, centered, he]
  apply (h T hT V).congr_fun
  intro s
  by_cases ht : s ∈ Ioc 0 T
  · rw [hl s ht.1, fvPath_jump hi hs]
  · simp [WindowItoTest.remainder, ht]

end LevyIntegration.Noise
