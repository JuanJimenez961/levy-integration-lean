module

public import LevyIntegration.Kernel.Lower
public import LevyIntegration.Rules.Localization

@[expose] public section

/-! # Exact Daniell and process criteria with predictable coefficients -/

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

theorem infinite_le_error (B : ξ.KernelModel) (hw : B.FiniteWindows)
    (hp : ξ.Predictable H) (hs : ξ.SimpleField G) :
    P {ω | B.mass H ω = ∞} ≤ B.cap (H-G) := by
  have hn : ξ.SimpleField (-G) := by simpa using hs.smul (-1)
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min (B.mass_meas (hp.sub hs.1))
  have hu := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
  rw [one_mul] at hu
  refine le_trans (measure_mono_ae ?_) hu
  filter_upwards [hw.simple hn] with ω hg h
  have he : B.mass (H-G) ω = ∞ := by
    by_contra hf
    have hfin := (B.difference (hp.sub hs.1) hn.1 hf hg).1
    rw [show H-G- -G = H by abel] at hfin
    exact hfin h
  exact le_min le_rfl (le_top.trans_eq he.symm)

theorem admissible_of_daniell (B : ξ.KernelModel) (hw : B.FiniteWindows)
    (hp : ξ.Predictable H) (hi : (B.rule hw).DaniellIntegrable H) : B.Admissible H := by
  obtain ⟨F,hf,ht⟩ := hi
  simp only [fun n => (B.rule hw).outerMean_eq (hp.sub (hf n).1)] at ht
  have hu := (B.mean_tendsto_iff hw (F := fun n => H-F n)
    (fun n => hp.sub (hf n).1)).mp ht
  have h := ge_of_tendsto' hu fun n => B.infinite_le_error hw hp (hf n)
  simpa only [Admissible,ae_iff,ne_eq,not_not] using nonpos_iff_eq_zero.mp h

theorem daniell_integrable_iff (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H) :
    (B.rule hw).DaniellIntegrable H ↔ B.Admissible H :=
  ⟨B.admissible_of_daniell hw hp,fun h => h.integrable hw hp⟩

theorem daniell_criterion (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H) :
    (∃ I, (B.rule hw).Extension H I) ↔ B.Admissible H :=
  ⟨fun ⟨_,h⟩ => B.admissible_of_daniell hw hp h.integrable,
    fun h => (h.integrable hw hp).exists_extension hp⟩

theorem extension_iff (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H) :
    (B.rule hw).Extension H I ↔ B.IsIntegral H I := by
  refine ⟨fun hi => ?_,fun hi => hi.extension hw⟩
  obtain ⟨J,hj⟩ := B.exists_integral hp (B.admissible_of_daniell hw hp hi.integrable)
  exact hj.congr ((hj.extension hw).unique hi hp)

theorem process_iff (B : ξ.KernelModel) (hw : B.FiniteWindows) :
    (B.rule hw).IsProcess H X ↔ B.IsProcess H X :=
  ⟨fun h => ⟨h.predictable,fun t => (B.extension_iff hw (h.predictable.upTo t)).mp (h.value t)⟩,
    fun h => ⟨h.predictable,fun t => (h.value t).extension hw⟩⟩

theorem local_iff (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H) :
    (B.rule hw).LocallyIntegrable H ↔ B.LocallyAdmissible H :=
  forall_congr' fun t => B.daniell_integrable_iff hw (hp.upTo t)

theorem process_criterion (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H) :
    (∃ X, B.IsProcess H X ∧ Adapted ξ.F X ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime ξ.F τ → B.IsProcess (stopAt τ H) (stoppedProcess X τ)) ↔
    B.LocallyAdmissible H := by
  simpa only [B.process_iff hw,B.local_iff hw hp] using
    SimpleRule.process_criterion (B.regular hw) hp

theorem associativity (B : ξ.KernelModel) (hw : B.FiniteWindows) (hp : ξ.Predictable H)
    (ha : B.Admissible H) (hg : ξ.Predictable G) :
    ((B.rule hw).weighted (B.continuous hw) hp (ha.integrable hw hp)).Extension G I ↔
      B.IsIntegral (G*H) I :=
  (SimpleRule.associativity _ _ _ hg).trans (B.extension_iff hw (hg.mul hp))

end KernelModel
end LevyIntegration.Noise
