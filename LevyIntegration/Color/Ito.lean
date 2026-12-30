module

public import LevyIntegration.Color.Process
public import LevyIntegration.Pair.Ito

@[expose] public section

/-! # Itô's formula with an original-field colored Daniell gradient integral -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {ι : Type*} [Fintype ι] {F L : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
    {f : (ι → ℝ) → ℝ} {Z : ℝ≥0 → Ω → ℝ}

theorem original_gradient_domain (hk : Measurable κ) (hκ : Integrable κ)
    (hv : ∀ i, (W.coloredRule a hk hκ).IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 1 f) :
    ξ.LocallyAdmissible (a • gradientField V f F) ∧ LocallyTested ξ κ (gradientField V f F) := by
  have ha i := original_adapted hk hκ (hv i)
  have hp := gradientField_predictable (fun i => (hv i).predictable) ha hf
  choose Y hy using (W.colored_laws a hk hκ).gradient_local (fun i => (hv i).predictable)
    (fun i => (hv i).integral) ha (ae_all_iff.mpr fun i =>
      original_cadlag hk hκ (hv i) (hr i)) hf
  exact original_process_finite hk hκ
    (show (W.coloredRule a hk hκ).IsProcess (gradientField V f F) Y from
      ⟨hp,fun t => (hy t).2⟩)

variable [DecidableEq ι]

theorem original_ito_process (hk : Measurable κ) (hκ : Integrable κ)
    (hl : ∀ i, LocalColorLimit ξ κ (F i) (L i))
    (hv : ∀ i, (W.coloredRule a hk hκ).IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f)
    (hz : (W.coloredRule a hk hκ).IsProcess (gradientField V f F) Z)
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      HessianIntegrable (vectorPath V ω) f (covariationDensity L ω) t ∧
      ChangeOfVariables (vectorPath V ω) f (covariationDensity L ω) (realPath Z ω) t := by
  have hu i := ((hl i).process_iff W a hk hκ).mp (hv i)
  refine (W.colored_laws a hk hκ).changeOfVariables (fun i => (hv i).predictable)
    (fun i => (hv i).integral) (fun i => (hu i).adapted)
    (ae_all_iff.mpr fun i => (hu i).cadlag (hr i)) hf hz.integral hzc
    (fun T => continuousBracket T L) (fun _ => pair_rawCovariation hu hr)
    (fun _ _ => rfl) ?_
  intro T hT
  filter_upwards [continuousBracket_spec (fun i => (hl i).target)
    (fun i => (hl i).finite) hT.le] with ω hω
  exact funext fun i => funext fun j => (hω i j).1

theorem original_ito_of_fields (W : ξ.GaussianWhite) (a : ℝ)
    (hk : Measurable κ) (hκ : Integrable κ) (hp : ∀ i, ξ.Predictable (F i))
    (ha : ∀ i, ξ.LocallyAdmissible (a • F i)) (ht : ∀ i, LocallyTested ξ κ (F i))
    (hf : ContDiff ℝ 2 f) :
    ∃ L V Z, (∀ i, LocalColorLimit ξ κ (F i) (L i)) ∧
      (∀ i, (W.coloredRule a hk hκ).IsProcess (F i) (V i) ∧ ∀ ω, IsCadlag (fun t => V i t ω)) ∧
      (W.coloredRule a hk hκ).IsProcess (gradientField V f F) Z ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity L ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (covariationDensity L ω) (realPath Z ω) t := by
  choose L hl using fun i => W.exists_localColorLimit hk hκ (hp i) (ht i)
  choose V hv had hc using fun i =>
    (W.original_process_criterion a hk hκ (hp i)).mpr ⟨ha i,ht i⟩
  have hr i := ae_of_all P fun ω => (hc i ω).isRightContinuous
  have hd := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨Z,hz,_,hz'⟩ := (W.original_process_criterion a hk hκ
    (gradientField_predictable hp had hd)).mpr (original_gradient_domain hk hκ hv hr hd)
  exact ⟨L,V,Z,hl,fun i => ⟨hv i,hc i⟩,hz,hz',
    original_ito_process hk hκ hl hv hr hf hz (ae_of_all _ fun ω => (hz' ω).isRightContinuous)⟩

end GaussianWhite
end LevyIntegration.Noise
