module

public import LevyIntegration.Kernel.Laws
import all LevyIntegration.Rules.Weight

@[expose] public section

/-! # Daniell mean on the original admissible simple tests -/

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

/-- Test only simple fields with an integral. The mean is defined on
arbitrary envelopes. No global finite-window assumption is made. -/
def mean (B : ξ.KernelModel) (H : Field d Ω) : ℝ≥0∞ :=
  ⨆ (S : Field d Ω) (_ : ξ.SimpleField S) (_ : ∀ z, |S z| ≤ |H z|)
    (I : Ω → ℝ) (_ : B.IsIntegral S I), capNorm P I

theorem mean_eq_rule (B : ξ.KernelModel) (hw : B.FiniteWindows) (H : Field d Ω) :
    B.mean H = (B.rule hw).mean H := rfl

theorem cap_le_mean (hs : ξ.SimpleField G) (hi : B.IsIntegral G I)
    (hb : ∀ z, |G z| ≤ |H z|) : capNorm P I ≤ B.mean H :=
  le_iSup_of_le G (le_iSup_of_le hs (le_iSup_of_le hb
    (le_iSup_of_le I (le_iSup_of_le hi le_rfl))))

theorem IsIntegral.simple_limit (hi : B.IsIntegral H I) :
    ∃ (S : ℕ → Field d Ω) (Z : ℕ → Ω → ℝ), (∀ n, ξ.SimpleField (S n)) ∧
      (∀ n, B.IsIntegral (S n) (Z n)) ∧ (∀ n z, |S n z| ≤ |H z|) ∧
      Tendsto (fun n => B.cap (H-S n)) atTop (𝓝 0) ∧ TendstoInMeasure P Z atTop I := by
  obtain ⟨F,hf,hb,he,ht⟩ := ξ.simple_dominated hi.predictable
  choose Z hz using fun n => B.exists_integral (hf n).1 (hi.admissible.mono (hb n))
  have hl := hi.admissible.cap_limit (F := fun n => H-F n)
    (fun n => hi.predictable.sub (hf n).1) he (fun z => by
      simpa using (tendsto_const_nhds (x := H z)).sub (ht z))
  exact ⟨F,Z,hf,hz,hb,hl,hi.tendsto_of_cap hz hl⟩

theorem IsIntegral.mean_bound (hi : B.IsIntegral G I) (hb : ∀ z, |G z| ≤ |H z|) :
    capNorm P I ≤ B.mean H := by
  obtain ⟨S,Z,hs,hz,hb',_,ht⟩ := hi.simple_limit
  obtain ⟨φ,_,hφ⟩ := ht.exists_seq_tendsto_ae
  let U := fun n ω => min 1 ‖Z (φ n) ω‖ₑ
  have hu n : AEMeasurable (U n) P := aemeasurable_const.min (hz _).measurable.eNorm
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (u := atTop) hu).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n =>
      cap_le_mean (hs (φ n)) (hz (φ n)) (fun z => (hb' _ z).trans (hb z))).frequently))
  filter_upwards [hφ] with ω hω
  exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.ge

/-- The test supremum respects every predictable reweighting, including
weights with zeros and weights without an integral on the whole space. -/
theorem weighted_mean (B : ξ.KernelModel) (hp : ξ.Predictable H) (G : Field d Ω) :
    (B.weighted hp).mean G = B.mean (G*H) := by
  apply le_antisymm
  · refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I =>
      iSup_le fun hi => ((B.weighted_integral hp hs.1).mp hi).mean_bound fun z => ?_
    simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb => iSup_le fun I =>
    iSup_le fun hi => ?_
  obtain ⟨he,hb'⟩ := SimpleRule.divide_test hb
  exact ((B.weighted_integral hp (hs.1.div hp)).mpr (by rw [he]; exact hi)).mean_bound hb'

theorem normalized_mean (B : ξ.KernelModel) (H : Field d Ω) :
    B.normalizedRule.mean (H/B.normalizer) = B.mean H := by
  change (B.weighted B.normalizer_pred).mean _ = _
  rw [weighted_mean,cancel_normalizer]

theorem mean_iff_cap (B : ξ.KernelModel) {F : ℕ → Field d Ω} (hf : ∀ n, ξ.Predictable (F n)) :
    Tendsto (fun n => B.mean (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => B.cap (F n)) atTop (𝓝 0) := by
  have h := B.normalized.mean_tendsto_iff B.normalized_finite
    (fun n => (hf n).div B.normalizer_pred)
  change Tendsto (fun n => B.normalizedRule.mean (F n/B.normalizer)) _ _ ↔ _ at h
  simpa only [normalized_mean,cap,normalized_mass] using h

end KernelModel
end LevyIntegration.Noise
