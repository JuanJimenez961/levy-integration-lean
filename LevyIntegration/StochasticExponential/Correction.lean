module

public import LevyIntegration.StochasticExponential.Lebesgue
import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-! # Exponential correction for a continuous bracket on an atomless clock -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

variable {c U P : ℝ → ℝ}

def LocalDensity (c : ℝ → ℝ) (μ : Measure ℝ := volume) : Prop :=
  ∀ T : ℝ, 0 ≤ T → IntegrableOn c (Ioc 0 T) μ

def correction (μ : Measure ℝ) (c : ℝ → ℝ) (s : ℝ) := Real.exp (primitive μ c s)

@[simp] theorem correction_zero (μ : Measure ℝ) (c : ℝ → ℝ) : correction μ c 0 = 1 := by
  simp [correction]

variable {μ : Measure ℝ} [NullSingletonClass μ]

theorem LocalDensity.continuous (hc : LocalDensity c μ) : Continuous (correction μ c) :=
  Real.continuous_exp.comp (primitive_continuous hc)

theorem LocalDensity.left (hc : LocalDensity c μ) (s : ℝ) :
    leftLim (correction μ c) s = correction μ c s :=
  leftLim_eq_of_tendsto (hc.continuous.continuousWithinAt.tendsto)

theorem LocalDensity.weight (hc : LocalDensity c μ) (hu : IsCadlag U) :
    LocalDensity (fun s => leftLim U s * c s) μ := by
  intro T ht
  have hi := hc T ht
  obtain ⟨K,_,hb⟩ := cadlag_bound hu T
  have hm : AEStronglyMeasurable (leftLim U) (μ.restrict (Ioc 0 T)) :=
    hu.isRightContinuous.stronglyMeasurable.aestronglyMeasurable.congr (EventuallyEq.symm (ae_left (μ := μ) hu T))
  apply (hi.norm.const_mul K).mono' (hm.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_left (μ := μ) hu T] with s hs he
  rw [Pi.mul_apply,norm_mul,he]
  exact mul_le_mul_of_nonneg_right (hb s (Ioc_subset_Icc_self hs)) (norm_nonneg _)

private theorem continuous_slope : Continuous (dslope Real.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl|h
  · exact continuousAt_dslope_same.mpr (Real.differentiable_exp _)
  exact (continuousAt_dslope_of_ne h).mpr Real.continuous_exp.continuousAt

private theorem exp_difference (u v : ℝ) :
    Real.exp v - Real.exp u = Real.exp u * dslope Real.exp 0 (v-u) * (v-u) := by
  have he := sub_smul_dslope Real.exp 0 (v-u)
  rw [sub_zero,smul_eq_mul,Real.exp_zero] at he
  have h' : Real.exp u * Real.exp (v-u) = Real.exp v := by
    rw [← Real.exp_add,add_sub_cancel]
  linear_combination -Real.exp u * he - h'

theorem LocalDensity.correction_limit (hc : LocalDensity c μ) (hu : IsCadlag U)
    (hp : IsCadlag P) (hT : 0 < T) :
    Tendsto (cells T (fun l r => P l * U r * (correction μ c r - correction μ c l))) atTop
      (𝓝 (∫ s in Ioc 0 T, (leftLim P s * correction μ c s) * (leftLim U s * c s) ∂μ)) := by
  let D := primitive μ c
  let A := correction μ c
  let F := fun l r => P l * U r * (A l * dslope Real.exp 0 (D r - D l))
  have hD : Continuous D := primitive_continuous hc
  have hA : Continuous A := hc.continuous
  have he : cells T (fun l r => P l * U r * (A r - A l)) =
      cells T (fun l r => F l r * (D r - D l)) := by
    congr 1
    funext l r
    dsimp only [F,A,correction,D]
    rw [exp_difference]
    ring
  rw [he]
  obtain ⟨B,hB,hb⟩ := cadlag_bound hp T
  obtain ⟨K,_,hk⟩ := cadlag_bound hu T
  have hcont : Continuous (fun z : ℝ × ℝ =>
      A z.1 * dslope Real.exp 0 (D z.2 - D z.1)) :=
    (hA.comp continuous_fst).mul (continuous_slope.comp
      ((hD.comp continuous_snd).sub (hD.comp continuous_fst)))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 T ×ˢ Icc 0 T)).exists_bound_of_continuousOn hcont.continuousOn
  have hb' (l) (hl : l ∈ Icc 0 T) (r) (hr : r ∈ Icc 0 T) :
      ‖F l r‖ ≤ B * K * M := by
    dsimp only [F]
    rw [norm_mul,norm_mul]
    have h' := mul_le_mul (hb l hl) (hk r hr) (norm_nonneg _) hB
    exact mul_le_mul h' (hM (l,r) ⟨hl,hr⟩) (norm_nonneg _) ((by positivity : 0 ≤ ‖P l‖ * ‖U r‖).trans h')
  have hlim := density_limit hT (hc T hT.le)
    (G := fun s => leftLim P s * U s * A s) hb' (by
      refine ae_of_all _ fun s l r hl hr => ?_
      have h' := (hcont.tendsto (s,s)).comp
        ((hl.mono_right nhdsWithin_le_nhds).prodMk_nhds (hr.mono_right nhdsWithin_le_nhds))
      simp only [comp_def,sub_self,dslope_same,Real.deriv_exp,Real.exp_zero,mul_one] at h'
      exact (((hp.tendsto_nhdsLT_leftLim s).comp hl).mul
        ((continuousWithinAt_Ioi_iff_Ici.mp (hu.isRightContinuous s)).tendsto.comp hr)).mul h')
  convert hlim using 2
  apply integral_congr_ae
  filter_upwards [ae_left (μ := μ) hu T] with s hs
  dsimp only [A]
  rw [hs]
  ring

theorem LocalDensity.drift_limit (hc : LocalDensity c μ) (hu : IsCadlag U)
    (hp : IsCadlag P) (hT : 0 < T) :
    let D := primitive μ (fun s => leftLim U s * c s)
    Tendsto (cells T (fun l r => P l * correction μ c l * (D r - D l))) atTop
      (𝓝 (∫ s in Ioc 0 T, (leftLim P s * correction μ c s) * (leftLim U s * c s) ∂μ)) := by
  obtain ⟨K,_,hb⟩ := cadlag_bound (hp.mul hc.continuous.isCadlag) T
  apply density_limit hT (hc.weight hu T hT.le) (K := K) (fun l hl _ _ => hb l hl)
  exact ae_of_all _ fun s l _ hl _ =>
    ((hp.tendsto_nhdsLT_leftLim s).comp hl).mul
      ((hc.continuous.tendsto s).comp (hl.mono_right nhdsWithin_le_nhds))

end LevyIntegration.Exponential
