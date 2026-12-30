module

public import LevyIntegration.Ito.Chain
public import LevyIntegration.Process.MarkedKernel
public import LevyIntegration.JumpTimes

@[expose] public section

/-! # Itô's formula for a compensated Poisson integral of finite variation

The linear term is written as a difference of absolutely convergent integrals.
The correction is an unconditional sum over times, with the state evaluated
on the left. The test may depend on time. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration
open Ito

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {q : Mark d → ℝ} {T : ℝ}

namespace Ito

theorem measurable_prelimit (μ : Measure (Mark d)) [SFinite μ] (hq : Measurable q) :
    Measurable (timePrelimit markTime μ q) := by
  have hm : Measurable (fun p : ℝ × Mark d => if markTime p.2 < p.1 then q p.2 else 0) :=
    Measurable.ite (measurableSet_lt (measurable_markTime.comp measurable_snd) measurable_fst)
      (hq.comp measurable_snd) measurable_const
  have he : timePrelimit markTime μ q =
      fun t => ∫ a, if markTime a < t then q a else 0 ∂μ := by
    funext t
    rw [timePrelimit, ← integral_indicator (measurable_markTime measurableSet_Iio)]
    simp [indicator]
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Jump remainder, including the endpoint T. -/
def WindowItoTest.remainder (V : WindowItoTest T) (s x u : ℝ) :=
  if s ∈ Ioc 0 T then V.v s (x + u) - V.v s x - V.vx s x * u else 0

theorem WindowItoTest.remainder_le (V : WindowItoTest T) (s x u : ℝ) :
    ‖V.remainder s x u‖ ≤ (V.bound + V.bound) * ‖u‖ := by
  unfold remainder
  split
  · next hs =>
    have ht : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    rw [← V.secant_mul_sub ht, add_sub_cancel_left, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (V.norm_secant ht _ _) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (V.bound_vx _ ht _) (norm_nonneg _))))
  · rw [norm_zero]
    exact mul_nonneg (add_nonneg V.bound_nonneg V.bound_nonneg) (norm_nonneg _)

end Ito

namespace Noise

/-- Finite-variation process, evaluated with the terminal time included. -/
def fvPath (ξ : Noise d P) (q : Mark d → ℝ) (ω : Ω) (s : ℝ) :=
  timePrimitive markTime (ξ.N ω) q s - timePrimitive markTime ξ.intensity q s

/-- Left-limit process, evaluated with the terminal time excluded. -/
def fvLeft (ξ : Noise d P) (q : Mark d → ℝ) (ω : Ω) (s : ℝ) :=
  timePrelimit markTime (ξ.N ω) q s - timePrelimit markTime ξ.intensity q s

theorem fvPath_left {ω : Ω} (hi : Integrable q ξ.intensity)
    (hs : Integrable q (ξ.N ω)) (s : ℝ) :
    Tendsto (ξ.fvPath q ω) (𝓝[<] s) (𝓝 (ξ.fvLeft q ω s)) :=
  (timePrimitive_left measurable_markTime hs s).sub
    (timePrimitive_left measurable_markTime hi s)

theorem fvPath_jump {ω : Ω} (hi : Integrable q ξ.intensity)
    (hs : Integrable q (ξ.N ω)) (s : ℝ) :
    ξ.fvPath q ω s - ξ.fvLeft q ω s = sliceValue (ξ.N ω) q s := by
  rw [fvPath, fvLeft, sub_sub_sub_comm, timePrimitive_sub_prelimit measurable_markTime hs,
    timePrimitive_sub_prelimit measurable_markTime hi,
    Measure.restrict_eq_zero.mpr (ξ.intensity_time_null s), integral_zero_measure, sub_zero]
  rfl

theorem sliceValue_zero_intensity {μ : Measure (Mark d)} (h : SimpleSample μ)
    (ξ : Noise d P) (q : Mark d → ℝ) :
    ∀ᵐ a ∂ξ.intensity, sliceValue μ q (markTime a) = 0 := by
  let S := markTime '' {a | μ {a} ≠ 0}
  have hc : S.Countable := h.countable.image _
  rw [ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hc).mpr
    (fun t _ => ξ.intensity_time_null t))
  intro a ha
  by_cases he : markTime a ∈ S
  · exact mem_iUnion₂.mpr ⟨markTime a, he, rfl⟩
  · exact (ha (by rw [sliceValue, Measure.restrict_eq_zero.mpr (h.slice_null he),
      integral_zero_measure])).elim

/-- The predictable linear coefficient in the finite-variation formula. -/
def itoLinear (ξ : Noise d P) (R : MarkField d Ω) (V : WindowItoTest T) :
    MarkField d Ω := fun ω a => if markTime a ∈ Ioc 0 T then
      V.vx (markTime a) (ξ.fvLeft (R ω) ω (markTime a)) * R ω a else 0

set_option maxHeartbeats 800000 in
/-- Scalar pure-jump Itô formula with finite variation. On a single event
the conclusion holds for every positive horizon and every admissible test. -/
theorem RealPredictable.ito_finiteVariation {R : MarkField d Ω} (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 < T → ∀ V : WindowItoTest T,
      let X := ξ.fvPath (R ω) ω
      let L := ξ.fvLeft (R ω) ω
      HasSum (fun s => V.remainder s (L s) (X s - L s))
        (V.v T (X T) - V.v 0 (X 0) - (∫ s in Ioc 0 T, V.vs s (L s)) -
          ξ.centered (ξ.itoLinear R V) ω) := by
  filter_upwards [ξ.ae_simpleSample, hR.integrable_sample hf, hR.integrable_path hf] with ω h hs hi
  let q := R ω
  have hq := hR.path ω
  intro T hT V X L
  let _ := h.sigmaFinite
  let S := markTime (d := d) ⁻¹' Ioc 0 T
  have hm : MeasurableSet S := measurable_markTime measurableSet_Ioc
  let A := ξ.itoLinear R V ω
  let C := fun a => V.remainder (markTime a) (L (markTime a)) (q a)
  let G := fun a => V.secant (markTime a) (L (markTime a)) (X (markTime a)) * q a
  have hj (s : ℝ) : X s - L s = sliceValue (ξ.N ω) q s := fvPath_jump hi hs s
  have ml : Measurable (fun a : Mark d => L (markTime a)) :=
    ((measurable_prelimit (ξ.N ω) hq).sub
      (measurable_prelimit ξ.intensity hq)).comp measurable_markTime
  have ma := (V.meas_vx.comp (measurable_markTime.prodMk ml)).mul hq
  have ia : Integrable A (ξ.N ω) := by
    refine (hs.norm.const_mul V.bound).mono' (Measurable.ite hm ma measurable_const).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    unfold A itoLinear
    split
    · next ha => exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (V.bound_vx _ ⟨ha.1.le,ha.2⟩ _) (norm_nonneg _))
    · rw [norm_zero]
      exact mul_nonneg V.bound_nonneg (norm_nonneg _)
  have ic : Integrable C (ξ.N ω) := by
    have mc := ((V.meas_v.comp (measurable_markTime.prodMk (ml.add hq))).sub
      (V.meas_v.comp (measurable_markTime.prodMk ml))).sub ma
    exact (hs.norm.const_mul (V.bound + V.bound)).mono'
      (Measurable.ite hm mc measurable_const).aestronglyMeasurable
      (ae_of_all _ fun a => V.remainder_le _ _ _)
  have raw : (∫ a in S, G a ∂ξ.N ω) =
      (∫ a, A a ∂ξ.N ω) + ∫ a, C a ∂ξ.N ω := by
    rw [← integral_indicator hm, ← integral_add ia ic]
    apply integral_congr_ae
    filter_upwards [h.carried] with a ha
    by_cases ht : markTime a ∈ Ioc 0 T
    · have he := (hj (markTime a)).trans (h.sliceValue_at q a ha)
      have hd := V.secant_mul_sub (show markTime a ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩)
        (L (markTime a)) (X (markTime a))
      rw [he] at hd
      rw [indicator_of_mem (show a ∈ S from ht)]
      change G a = A a + C a
      simp only [G, hd, C, WindowItoTest.remainder, A, itoLinear, ite_eq_left ht,
        show L (markTime a) + q a = X (markTime a) by linarith]
      change _ = V.vx _ (L _) * _ + (_ - _ - V.vx _ (L _) * _)
      ring
    · simp only [indicator_of_notMem (show a ∉ S from ht), A, itoLinear, C,
        WindowItoTest.remainder, ite_eq_right ht, zero_add]
  have drift : (∫ a in S, G a ∂ξ.intensity) = ∫ a, A a ∂ξ.intensity := by
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [sliceValue_zero_intensity h ξ q] with a ha
    have he := sub_eq_zero.mp ((hj (markTime a)).trans ha)
    by_cases ht : markTime a ∈ Ioc 0 T
    · rw [indicator_of_mem (show a ∈ S from ht)]
      simp only [G, he, V.secant_self, A, itoLinear, ite_eq_left ht]
      rfl
    · simp [indicator_of_notMem (show a ∉ S from ht), A, itoLinear, ht]
  have hsum := h.hasSum_slices q (fun s u => V.remainder s (L s) u)
    (fun s => by simp [WindowItoTest.remainder]) ic
  have he := timePrimitive_change_of_variables measurable_markTime hq hs hi hT V
    (X := X) (Xm := L) (fun _ => rfl) (fun _ => rfl)
  change V.v T (X T) - V.v 0 (X 0) = (∫ s in Ioc 0 T, V.vs s (L s)) +
    (∫ a in S, G a ∂ξ.N ω) - ∫ a in S, G a ∂ξ.intensity at he
  rw [raw, drift] at he
  have eq : V.v T (X T) - V.v 0 (X 0) - (∫ s in Ioc 0 T, V.vs s (L s)) -
      ξ.centered (ξ.itoLinear R V) ω = ∫ a, C a ∂ξ.N ω := by
    change _ - ((∫ a, A a ∂ξ.N ω) - ∫ a, A a ∂ξ.intensity) = _
    linarith
  rw [eq]
  exact hsum.congr_fun fun s => by rw [hj]

/-- Deterministic specialization. -/
theorem ito_finiteVariation (hq : Measurable q) (hi : Integrable q ξ.intensity) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 < T → ∀ V : WindowItoTest T,
      let X := ξ.fvPath q ω
      let L := ξ.fvLeft q ω
      HasSum (fun s => V.remainder s (L s) (X s - L s))
        (V.v T (X T) - V.v 0 (X 0) - (∫ s in Ioc 0 T, V.vs s (L s)) -
          ξ.centered (ξ.itoLinear (fun _ => q) V) ω) :=
  (ξ.kernel_predictable hq).ito_finiteVariation (kernel_first hi)

end Noise
end LevyIntegration
