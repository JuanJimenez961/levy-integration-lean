module

public import LevyIntegration.JumpMean
public import LevyIntegration.DriftNecessity
public import LevyIntegration.ReverseCompensation

@[expose] public section

/-! # Necessity of both characteristic integrals for Daniell integrability -/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {n : ℕ} {D : Set (ST d)}


namespace Noise

def obs (ξ : Noise d P) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ a, sampled H ω a ∂ξ.N ω

theorem obs_meas (hH : ξ.Predictable H) : AEMeasurable (ξ.obs H) P := by
  have h : ξ.MarkedPredictable (sampled H) :=
    hH.marked (g := fun z => (min 1 ‖z.1*z.2‖ₑ) ^ (2:ℝ)) (by fun_prop)
  exact h.aemeasurable

theorem obs_sub_finite (hH : ξ.Predictable H) {ω : Ω}
    (h₁ : ξ.obs H ω ≠ ∞) (h₂ : ξ.obs G ω ≠ ∞) : ξ.obs (H-G) ω ≠ ∞ := by
  have hm : Measurable (sampled H ω) :=
    (measurable_const.min (hH.jump.path ω).eNorm).pow_const _
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show (2:ℝ≥0∞) ≠ ∞ by norm_num)
    (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩)) ?_
  unfold obs
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  refine lintegral_mono fun a => ?_
  simp only [sampled, Pi.sub_apply, sub_mul]
  exact cap_sub_le _ _

theorem SimpleField.obs_finite (hH : ξ.SimpleField H) : ∀ᵐ ω ∂P, ξ.obs H ω ≠ ∞ :=
  sampled_finite_of_stop hH.1 hH.admissible (hH.1.beforeLevel hH.1 hH.admissible)

/-- Subtracting a simple field cannot remove an infinite sum of capped squares. -/
theorem obs_infinite_le_mean (hH : ξ.Predictable H) (hG : ξ.SimpleField G) :
    P {ω | ξ.obs H ω = ∞} ≤ 400 * ξ.daniellMean (H-G) := by
  have hp := hH.sub hG.1
  have hm := (aemeasurable_const (b := (1:ℝ≥0∞))).min (obs_meas hp)
  have h := mul_meas_ge_le_lintegral₀ hm 1
  rw [one_mul] at h
  refine le_trans (measure_mono_ae ?_) (h.trans (sample_mean hp))
  have hn := (hG.smul (-1)).obs_finite
  filter_upwards [hn] with ω hw
  intro hi
  have he : ξ.obs (H-G) ω = ∞ := by
    by_contra hf
    have ht := obs_sub_finite hp hf hw
    rw [show H-G-(-1:ℝ) • G = H by simp] at ht
    exact ht hi
  simp only [he, min_eq_left le_top, le_refl]

/-- For finite characteristic mass, subtraction is a pathwise operation. -/
theorem mass_sub_finite (hH : ξ.Predictable H) {ω : Ω}
    (h₁ : ξ.mass H ω ≠ ∞) (h₂ : ξ.mass G ω ≠ ∞) : ξ.mass (H-G) ω ≠ ∞ := by
  have hm : Measurable fun y => ξ.characteristic (H (y,ω)) :=
    ξ.measurable_characteristic.comp (hH.measurable.comp measurable_prodMk_right)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show (16:ℝ≥0∞) ≠ ∞ by norm_num)
    (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩)) ?_
  unfold mass
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by norm_num : (16:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun _ => ξ.characteristic_sub_le _ _

end Noise


namespace Noise

theorem mass_infinite_le_mean (hH : ξ.Predictable H) (hG : ξ.SimpleField G)
    (hs : ∀ᵐ ω ∂P, ξ.obs H ω ≠ ∞) :
    P {ω | ξ.mass H ω = ∞} ≤ ξ.daniellMean (H-G) := by
  have hp := hH.sub hG.1
  have ht : ∀ᵐ ω ∂P, ξ.obs (H-G) ω ≠ ∞ := by
    filter_upwards [hs,hG.obs_finite] with ω h₁ h₂
    exact obs_sub_finite hH h₁ h₂
  have hf := intensity_finite_of_sample hp ht
  refine (measure_mono_ae ?_).trans (bad_drift_le_mean hp hf
    (ξ.integral_dominated_mean (H := H-G)))
  filter_upwards [(hG.smul (-1)).admissible] with ω hw
  intro hi
  by_contra hn
  have ht := mass_sub_finite hp hn (show ξ.mass ((-1:ℝ) • G) ω ≠ ∞ from hw)
  rw [show H-G-(-1:ℝ) • G = H by simp] at ht
  exact ht hi

/-- Daniell integrability is defined only by approximation in the mean.
No convergence of the corresponding random variables is assumed. -/
def DaniellIntegrable (ξ : Noise d P) (H : Field d Ω) : Prop :=
  ∃ S : ℕ → Field d Ω, (∀ j, ξ.SimpleField (S j)) ∧
    Tendsto (fun j => ξ.outerMean (H-S j)) atTop (𝓝 0)

/-- Necessity for the homogeneous pure-jump basis. First exclude infinitely
many units of observed jump mass. Reverse compensation and the drift test
then exclude infinite characteristic mass. -/
theorem DaniellIntegrable.admissible (hi : ξ.DaniellIntegrable H)
    (hH : ξ.Predictable H) : ξ.admissible H := by
  obtain ⟨S,hs,ht⟩ := hi
  have he := fun j => outerMean_eq (hH.sub (hs j).1)
  simp_rw [he] at ht
  have ha : ∀ᵐ ω ∂P, ξ.obs H ω ≠ ∞ := by
    have hc := ENNReal.Tendsto.const_mul (a := 400) ht (.inr (by norm_num))
    rw [mul_zero] at hc
    have h := ge_of_tendsto' hc (fun j => obs_infinite_le_mean hH (hs j))
    simpa only [ae_iff, ne_eq, not_not] using (nonpos_iff_eq_zero.mp h)
  have h := ge_of_tendsto' ht (fun j => mass_infinite_le_mean hH (hs j) ha)
  change ∀ᵐ ω ∂P, ξ.mass H ω ≠ ∞
  simpa only [ae_iff, ne_eq, not_not] using (nonpos_iff_eq_zero.mp h)

theorem Extension.integrable {I : Ω → ℝ} (hi : ξ.Extension H I) :
    ξ.DaniellIntegrable H := by
  obtain ⟨S,_,h,hm,_⟩ := hi
  exact ⟨S, fun j => (simple_value_iff.mp (h j)).1, hm⟩

theorem Extension.admissible {I : Ω → ℝ} (hi : ξ.Extension H I)
    (hH : ξ.Predictable H) : ξ.admissible H :=
  hi.integrable.admissible hH

theorem daniell_integrable_iff (hH : ξ.Predictable H) :
    ξ.DaniellIntegrable H ↔ ξ.admissible H := by
  refine ⟨fun h => h.admissible hH, fun h => ?_⟩
  obtain ⟨_,hi⟩ := extension_exists hH h
  exact hi.integrable

theorem extension_iff_integral {I : Ω → ℝ} (hH : ξ.Predictable H) :
    ξ.Extension H I ↔ ξ.IsIntegral H I :=
  ⟨fun h => (integral_iff_extension hH (h.admissible hH)).mpr h,
    fun h => (integral_iff_extension hH h.1).mp h⟩

theorem extension_iff_canonical {I : Ω → ℝ} (hH : ξ.Predictable H) :
    ξ.Extension H I ↔ ξ.Canonical H I :=
  (extension_iff_integral hH).trans (integral_iff_canonical hH)

end Noise

end LevyIntegration
