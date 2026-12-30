module

public import LevyIntegration.Kernel.Integral
public import LevyIntegration.Color.Mean

@[expose] public section

/-! # Bounding the full simple-test supremum by the capped characteristic -/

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

def jumpBound (x : ℝ≥0∞) := x + x ^ (1/2:ℝ) + 2*x

def valueBound (x : ℝ≥0∞) := x + jumpBound x + energyBound x

theorem jumpBound_mono : Monotone jumpBound := fun _ _ h =>
  add_le_add (add_le_add h (ENNReal.rpow_le_rpow h (by norm_num))) (mul_le_mul' le_rfl h)

theorem valueBound_mono : Monotone valueBound := fun _ _ h =>
  add_le_add (add_le_add h (jumpBound_mono h)) (energyBound_mono h)

theorem jumpBound_limit {u : ℕ → ℝ≥0∞} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => jumpBound (u n)) atTop (𝓝 0) := by
  have h2 := ENNReal.Tendsto.const_mul (a := 2) h (.inr (by norm_num))
  simpa only [jumpBound,mul_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),zero_add]
    using (h.add (h.ennrpow_const (1/2:ℝ))).add h2

theorem valueBound_limit {u : ℕ → ℝ≥0∞} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => valueBound (u n)) atTop (𝓝 0) := by
  simpa only [valueBound,zero_add] using (h.add (jumpBound_limit h)).add (energyBound_tendsto h)

theorem cap_mono (B : ξ.KernelModel) (h : ∀ z, |G z| ≤ |H z|) :
    B.cap G ≤ 5 * B.cap H := by
  unfold cap
  rw [← lintegral_const_mul' _ _ (by norm_num : (5:ℝ≥0∞) ≠ ∞)]
  refine lintegral_mono fun ω => ?_
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ≥0∞) ≤ 5),mul_one]
  exact min_le_min (by norm_num) (B.mass_mono h ω)

theorem drift_bound (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    capNorm P (B.driftValue H) ≤ B.cap H := by
  refine lintegral_mono fun ω => min_le_min le_rfl ?_
  rw [B.mass_split hp]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (le_self_add.trans le_self_add)

theorem jump_bound (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    ξ.markCap cutSquare (scaleMark H B.K) ≤ B.cap H := by
  refine lintegral_mono fun ω => min_le_min le_rfl ?_
  rw [B.mass_split hp]
  exact le_add_self.trans le_self_add

theorem diffusion_bound (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    capEnergy (B.σ * H) P ≤ B.cap H := by
  refine lintegral_mono fun ω => min_le_min le_rfl ?_
  rw [B.mass_split hp]
  exact le_add_self

theorem IsIntegral.bound (hi : B.IsIntegral H I) :
    capNorm P I ≤ valueBound (B.cap H) := by
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  have hd := (B.driftValue_meas hi.predictable).aemeasurable (μ := P)
  have hj : capNorm P M ≤ jumpBound (B.cap H) :=
    hm.cap_bound.trans (jumpBound_mono (B.jump_bound hi.predictable))
  have hg : capNorm P Z ≤ energyBound (B.cap H) :=
    hz.mean_bound.trans ((B.W.mean_le_capped_pathEnergy _).trans
      (energyBound_mono (B.diffusion_bound hi.predictable)))
  have heq : capNorm P I = capNorm P (B.driftValue H + M + Z) :=
    lintegral_congr_ae (he.mono fun _ h => congrArg (fun x : ℝ => min 1 ‖x‖ₑ) h)
  rw [heq]
  exact (SimpleRule.expected_cap_add (hd.add hm.measurable) Z).trans
    (add_le_add ((SimpleRule.expected_cap_add hd M).trans
      (add_le_add (B.drift_bound hi.predictable) hj)) hg)

theorem mean_le (B : ξ.KernelModel) (hw : B.FiniteWindows) (H : Field d Ω) :
    (B.rule hw).mean H ≤ valueBound (5 * B.cap H) := by
  refine iSup_le fun S => iSup_le fun _ => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_
  exact (show B.IsIntegral S I from hi).bound.trans (valueBound_mono (B.cap_mono hb))

theorem mean_limit (B : ξ.KernelModel) (hw : B.FiniteWindows) {F : ℕ → Field d Ω}
    (ht : Tendsto (fun n => B.cap (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => (B.rule hw).mean (F n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := 5) ht (.inr (by norm_num))
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (valueBound_limit h)
    (fun _ => bot_le) (fun _ => B.mean_le hw _)

theorem continuous (B : ξ.KernelModel) (hw : B.FiniteWindows) :
    (B.rule hw).OrderContinuousOnSimple :=
  fun _ hs _ hf hb ht => B.mean_limit hw ((hw.simple hs).cap_limit hf hb ht)

theorem IsIntegral.tendsto_of_cap (hi : B.IsIntegral H I) {F : ℕ → Field d Ω}
    {Z : ℕ → Ω → ℝ} (hz : ∀ n, B.IsIntegral (F n) (Z n))
    (ht : Tendsto (fun n => B.cap (H-F n)) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop I := by
  have hu n := hi.sub (hz n)
  have h : TendstoInMeasure P (fun n => I-Z n) atTop (fun _ => 0) :=
    in_measure_of_mean (fun n => (hu n).measurable)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (valueBound_limit ht)
        (fun _ => bot_le) (fun n => (hu n).bound))
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  simpa only [Pi.sub_apply,sub_zero,norm_sub_rev (I _) (Z _ _)] using h ε hε

theorem IsIntegral.extension (hi : B.IsIntegral H I) (hw : B.FiniteWindows) :
    (B.rule hw).Extension H I := by
  obtain ⟨F,hf,_,he,ht⟩ := ξ.simple_dominated hi.predictable
  choose Z hz using fun n => B.exists_integral (hf n).1 (hw.simple (hf n))
  have hl := hi.admissible.cap_limit (F := fun n => H-F n)
    (fun n => hi.predictable.sub (hf n).1) he (fun z => by
      simpa using (tendsto_const_nhds (x := H z)).sub (ht z))
  refine ⟨F,Z,hf,hz,?_,hi.tendsto_of_cap hz hl⟩
  simp only [fun n => (B.rule hw).outerMean_eq (hi.predictable.sub (hf n).1)]
  exact B.mean_limit hw hl

theorem Admissible.integrable (ha : B.Admissible H) (hw : B.FiniteWindows)
    (hp : ξ.Predictable H) : (B.rule hw).DaniellIntegrable H := by
  obtain ⟨I,hi⟩ := B.exists_integral hp ha
  exact (hi.extension hw).integrable

end KernelModel
end LevyIntegration.Noise
