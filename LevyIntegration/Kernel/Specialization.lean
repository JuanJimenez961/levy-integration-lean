module

public import LevyIntegration.Kernel.Criterion
public import LevyIntegration.Mixed.Process
public import LevyIntegration.Rules.Basis

@[expose] public section

/-! # Recovery of the homogeneous mixed basis, including its Daniell mean -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}

theorem KernelModel.finiteWindows_of_bound (B : ξ.KernelModel) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (h : ∀ q, B.rate q 1 ≤ C) : B.FiniteWindows := by
  intro D _ hd
  refine ae_of_all _ fun ω => ne_top_of_le_ne_top ?_
    (lintegral_mono (μ := (base d).restrict D) fun y => h (y,ω))
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top hc hd

theorem MarkedJump.to_levy (hm : ξ.MarkedJump (jump H) I) (hp : ξ.Predictable H)
    (ha : ξ.admissible H) :
    ξ.IsIntegral H ((fun ω => ∫ y, ξ.drift (H (y,ω)) ∂base d) + I) := by
  refine (integral_iff_canonical hp).mpr ⟨ha,fun n => ?_⟩
  obtain ⟨Z,hz⟩ := exists_compensated (small_predictable hp ha n) (small_finite hp ha n)
  have h := hm.small.agree (hz.localCompensated (small_predictable hp ha n) (small_finite hp ha n))
  refine ⟨Z,hz,?_⟩
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (levelEvent_meas hp n)] with ω he hw
  have hu := he (by
    funext a
    exact congrArg (fun x => χ (x*a.2)) (stopped_eq_of_mass_lt (ξ := ξ) (H := H)
      (n := n) (ω := ω) hw a.1))
  simp only [Pi.sub_apply,largeSum] at hu
  simp only [Pi.add_apply,largeDrift]
  linarith

namespace MixedBasis

variable (V : ξ.MixedBasis)

/-- The constant-coefficient case uses the original Poisson marks. -/
def kernelModel : ξ.KernelModel where
  W := V.white
  b := fun _ => ξ.b
  σ := fun _ => V.σ
  K := fun _ a => a.2
  drift_pred := ⟨measurable_const,measurable_const⟩
  diffusion_pred := ⟨measurable_const,measurable_const⟩
  mark_pred := ⟨measurable_snd.snd,by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact measurable_snd⟩
  levy _ := ξ.levy

theorem kernel_rate (q : ST d × Ω) (h : ℝ) :
    V.kernelModel.rate q h = ξ.characteristic h + ‖V.σ*h‖ₑ ^ (2:ℝ) := rfl

theorem kernel_finiteWindows : V.kernelModel.FiniteWindows := by
  apply KernelModel.finiteWindows_of_bound _ (C := ξ.characteristic 1 + markSquare (V.σ*1))
  · exact ENNReal.add_ne_top.mpr ⟨ξ.characteristic_finite _,ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) eNorm_ne_top⟩
  · exact fun _ => le_rfl

theorem kernel_admissible_iff : V.kernelModel.Admissible H ↔ V.Admissible H := Iff.rfl

theorem of_kernel (hi : V.kernelModel.IsIntegral H I) : V.IsIntegral H I := by
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  have hj := MarkedJump.to_levy (ξ := ξ) (H := H) hm hi.predictable
    ((V.admissible_iff hi.predictable).mp hi.admissible).1
  exact (of_components (B := V) hi.predictable hj hz).congr he.symm

theorem kernel_integral_iff : V.kernelModel.IsIntegral H I ↔ V.IsIntegral H I := by
  refine ⟨V.of_kernel,fun hi => ?_⟩
  obtain ⟨J,hj⟩ := V.kernelModel.exists_integral hi.predictable hi.admissible
  exact hj.congr ((V.of_kernel hj).unique hi)

theorem kernel_process_iff : V.kernelModel.IsProcess H X ↔ V.IsProcess H X :=
  ⟨fun hx => ⟨hx.predictable,fun t => V.of_kernel (hx.value t)⟩,
    fun hx => ⟨hx.predictable,fun t => V.kernel_integral_iff.mpr (hx.value t)⟩⟩

/-- The supremum over simple tests is unchanged, even for nonpredictable envelopes. -/
theorem kernel_mean (H : Field d Ω) :
    (V.kernelModel.rule V.kernel_finiteWindows).mean H = V.rule.mean H := by
  apply le_antisymm
  · refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I =>
      iSup_le fun hi => ?_
    exact ((V.of_kernel hi).extension.mean_bound V.order_continuous hs.1).trans
      (V.rule.mean_mono hb)
  · refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I =>
      iSup_le fun hi => ?_
    have hk : (V.kernelModel.rule V.kernel_finiteWindows).value S I :=
      V.kernel_integral_iff.mpr ⟨hs.1,V.rule.extension_of_simple hs hi⟩
    exact le_iSup_of_le S (le_iSup_of_le hs (le_iSup_of_le hb
      (le_iSup_of_le I (le_iSup_of_le hk le_rfl))))

end MixedBasis

end LevyIntegration.Noise
