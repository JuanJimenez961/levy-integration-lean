module

public import LevyIntegration.Fubini.Localization

@[expose] public section

/-! # Integrable parameter envelopes and almost surely finite Gaussian energy -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Fubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {μ : Measure β} {h : α → Lp ℝ 2 μ} {H : α → β → ℝ}

variable {w : α → ℝ} {g : β → ℝ}

theorem l1_envelope (hw : Integrable w ρ) (hg : Integrable g μ)
    (hm : Measurable (uncurry H)) (hb : ∀ a b, |H a b| ≤ |w a| * |g b|) :
    (∀ a, Integrable (H a) μ) ∧ Integrable (uncurry H) (ρ.prod μ) :=
  ⟨fun a => (hg.abs.const_mul |w a|).mono'
    (hm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ (hb a)),
    (hw.abs.mul_prod hg.abs).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1 p.2)⟩

theorem l2_envelope [SigmaFinite μ] (hw : Integrable w ρ) (hg : MemLp g 2 μ)
    (hm : Measurable (uncurry H)) (hb : ∀ a b, |H a b| ≤ |w a| * |g b|) :
    (∀ a, MemLp (H a) 2 μ) ∧ Integrable (fun a => (eLpNorm (H a) 2 μ).toReal) ρ := by
  have he (a : α) (b : β) : ‖H a b‖ ≤ ‖(w a • g) b‖ := by
    simpa only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul] using hb a b
  have hm' a : Measurable (H a) := hm.comp measurable_prodMk_left
  have hf (a) := (hg.const_smul (w a)).mono (hm' a).aestronglyMeasurable (ae_of_all _ (he a))
  have hmeas : StronglyMeasurable (fun a => (eLpNorm (H a) 2 μ).toReal) := by
    simpa only [Lp.norm_toLp] using (sections hm hf).norm
  refine ⟨hf,(hw.abs.mul_const (eLpNorm g 2 μ).toReal).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun a => ?_)⟩
  have hle := ENNReal.toReal_mono (hg.const_smul (w a)).eLpNorm_lt_top.ne
    (eLpNorm_mono (hm' a).aestronglyMeasurable (he a))
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hle
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hle

end LevyIntegration.Fubini

namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : α → Field d Ω}

open GaussianWhite

variable {w : α → ℝ} {K : Field d Ω}

theorem energy_cover (hf : ∀ᵐ ω ∂P, pathEnergy K ω ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, pathEnergy K ω ≤ n := by
  filter_upwards [hf] with ω hω
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hω
  filter_upwards [eventually_ge_atTop n] with k hk using hn.le.trans (Nat.cast_le.mpr hk)

theorem GaussianWhite.fubini_of_envelope [SFinite ρ] (W : ξ.GaussianWhite)
    (hp : ξ.JointPredictable H) (hw : Integrable w ρ) (hk : ξ.Predictable K)
    (hf : ∀ᵐ ω ∂P, pathEnergy K ω ≠ ∞)
    (hb : ∀ a p, |H a p| ≤ |w a| * |K p|) : HasFubini ρ P W.LocalIntegral H := by
  have := ξ.isProbability
  let V n a := (stopRegion K n).indicator (H a)
  have hv n : ξ.JointPredictable (V n) := hp.restrict (predictable_stopRegion hk n)
  have hi n := l2_envelope hw ((fieldEnergy_ne_top_iff
    ((predictable_stopRegion hk n).indicator hk).measurable).mp (stopped_square hk n))
    (hv n).measurable (by
      intro a p
      by_cases h : p ∈ stopRegion K n <;> simp [V,h,hb])
  refine W.local_fubini (V := V) hp
    (fun n => measurableSet_le (measurable_pathEnergy hk) (measurable_const (a := (n:ℝ≥0∞))))
    (energy_cover hf) (fun n ω h a y => indicator_of_mem (mem_stopRegion h y) _)
    hv (fun n => (hi n).1) (fun n => (hi n).2)

end LevyIntegration.Noise
