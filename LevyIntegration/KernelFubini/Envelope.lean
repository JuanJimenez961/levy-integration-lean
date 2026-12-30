module

public import LevyIntegration.KernelFubini.Multiplier
public import LevyIntegration.Kernel.Extension

@[expose] public section

/-! # Stochastic Fubini under one admissible predictable envelope -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

namespace KernelModel

variable {B : ξ.KernelModel}
variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α} {V : α → Field d Ω}

open Fubini
variable {w : α → ℝ} [SFinite ρ]

/-- The envelope needs only the pathwise Lévy criterion. No first moment
of the large jumps, expected Gaussian energy or global moment of the
envelope integral is assumed. -/
theorem fubini_of_envelope (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hh : ξ.Predictable H) (ha : B.Admissible H)
    (hb : ∀ a q, |V a q| ≤ |w a| * |H q|) : HasFubini ρ P B.IsIntegral V := by
  let U := fun a => V a / H
  have hu : ξ.JointPredictable U :=
    ⟨hp.measurable.div (hh.measurable.comp measurable_snd),
      hp.predictable.div (hh.predictable.comp measurable_snd)⟩
  have he (a) : U a * H = V a := by
    funext q
    by_cases hz : H q = 0
    · have hv : V a q = 0 := abs_nonpos_iff.mp (by simpa [hz] using hb a q)
      simp [hz,hv]
    exact div_mul_cancel₀ _ hz
  have hm (a q) : |U a q| ≤ |w a| := by
    by_cases hz : H q = 0
    · simp [U,hz]
    rw [show U a q = V a q / H q from rfl,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hz)).mpr (hb a q)
  have ht : (B.weighted hh).Admissible 1 := by
    rw [weighted_admissible,one_mul]
    exact ha
  obtain ⟨I,hI,hi,hi',h⟩ := fubini_of_bounded hu hw hm ht
  refine ⟨I,hI,fun a => ?_,hi',?_⟩
  · simpa only [he] using (B.weighted_integral hh (hu.section_predictable a)).mp (hi a)
  have hmul : (fun q => ∫ a, U a q ∂ρ) * H = (fun q => ∫ a, V a q ∂ρ) := by
    funext q
    rw [Pi.mul_apply,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun a => congrFun (he a) q)
  rw [← hmul]
  exact (B.weighted_integral hh hu.integral).mp h

theorem daniell_fubini (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hh : ξ.Predictable H) (ha : B.DaniellIntegrable H)
    (hb : ∀ a q, |V a q| ≤ |w a| * |H q|) : HasFubini ρ P B.Extension V := by
  obtain ⟨I,hI,hi,hi',h⟩ := fubini_of_envelope hp hw hh ((B.full_integrable_iff hh).mp ha) hb
  exact ⟨I,hI,fun a => (B.full_extension_iff (hp.section_predictable a)).mpr (hi a),hi',
    (B.full_extension_iff hp.integral).mpr h⟩

end KernelModel

theorem MixedBasis.fubini_of_admissible {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [SFinite ρ] {V : α → Field d Ω}
    {w : α → ℝ} {L : ξ.MixedBasis} (hp : ξ.JointPredictable V) (hw : Integrable w ρ)
    (hh : ξ.Predictable H) (ha : L.Admissible H) (hb : ∀ a q, |V a q| ≤ |w a| * |H q|) :
    HasFubini ρ P L.IsIntegral V := by
  obtain ⟨I,hI,hi,hf,he⟩ := KernelModel.fubini_of_envelope hp hw hh
    (L.kernel_admissible_iff.mpr ha) hb
  exact ⟨I,hI,fun a => L.of_kernel (hi a),hf,L.of_kernel he⟩

end LevyIntegration.Noise
