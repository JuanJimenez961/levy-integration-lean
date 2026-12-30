module

public import LevyIntegration.DaniellCalculus.Raw
public import LevyIntegration.Calculus.Change

@[expose] public section

/-! # Jacod–Shiryaev formula starting from a space-time Daniell rule -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] {f : (ι → ℝ) → ℝ} {B : Ω → Ito.Bracket ι}

theorem Regular.gradient (h : D.Regular) (hv : ∀ i, D.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω))
    (hf : ContDiff ℝ 1 f) :
    ∃ Z, D.IsProcess (gradientField V f F) Z ∧ ∀ ω, IsCadlag (fun t => Z t ω) := by
  have hp := fun i => (hv i).predictable
  have ha := fun i => (hv i).adapted h.continuous h.adapted
  have hc := ae_all_iff.mpr fun i => (hv i).cadlag h (hr i)
  have hg := gradientField_predictable hp ha hf
  have hi : D.LocallyIntegrable (gradientField V f F) := by
    intro t
    obtain ⟨_,hu⟩ := h.laws.gradient_local hp (fun i => (hv i).integral) ha hc hf t
    exact hu.2.integrable
  obtain ⟨Z,hz,_,_,hc,_⟩ := (process_criterion h hg).mpr hi
  exact ⟨Z,hz,hc⟩

variable [DecidableEq ι]

theorem Regular.ito_process (h : D.Regular) (hv : ∀ i, D.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω))
    (hb : ∀ T, 0 < T → RawCovariationInMeasure P (vectorPath V) (fun ω => (B ω).restrict T))
    (hf : ContDiff ℝ 2 f) (hz : D.IsProcess (gradientField V f F) Z)
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      HessianIntegrable (vectorPath V ω) f (B ω).density t (B ω).clock ∧
      ChangeOfVariables (vectorPath V ω) f (B ω).density (realPath Z ω) t (B ω).clock :=
  h.laws.changeOfVariables (fun i => (hv i).predictable) (fun i => (hv i).integral)
    (fun i => (hv i).adapted h.continuous h.adapted)
    (ae_all_iff.mpr fun i => (hv i).cadlag h (hr i)) hf hz.integral hs
    (fun T ω => (B ω).restrict T) hb (fun _ _ => rfl) (fun _ _ => ae_of_all _ fun _ => rfl)

/-- The process versions and the atomless matrix clock are chosen before
the test function. For each C² function the identity and absolute
summability of the jump remainders hold simultaneously at all times. -/
theorem Regular.ito_of_fields (h : D.Regular) (hp : ∀ i, ξ.Predictable (F i))
    (hi : ∀ i, D.LocallyIntegrable (F i)) :
    ∃ (V : ι → ℝ≥0 → Ω → ℝ) (B : Ω → Ito.Bracket ι),
      (∀ i, D.IsProcess (F i) (V i) ∧ ∀ ω, IsCadlag (fun t => V i t ω)) ∧
      (∀ T, 0 < T → RawCovariationInMeasure P (vectorPath V) (fun ω => (B ω).restrict T)) ∧
      ∀ f : (ι → ℝ) → ℝ, ContDiff ℝ 2 f →
        ∃ Z, D.IsProcess (gradientField V f F) Z ∧ (∀ ω, IsCadlag (fun t => Z t ω)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
          HessianIntegrable (vectorPath V ω) f (B ω).density t (B ω).clock ∧
          ChangeOfVariables (vectorPath V ω) f (B ω).density (realPath Z ω) t (B ω).clock := by
  choose V hv _ _ hc _ using fun i => (process_criterion h (hp i)).mpr (hi i)
  have hr (i) := ae_of_all P fun ω => (hc i ω).isRightContinuous
  obtain ⟨B,hb⟩ := h.exists_bracket hv hr
  refine ⟨V,B,fun i => ⟨hv i,hc i⟩,hb,fun f hf => ?_⟩
  obtain ⟨Z,hz,hs⟩ := h.gradient hv hr (hf.of_le (by norm_num))
  exact ⟨Z,hz,hs,h.ito_process hv hr hb hf hz (ae_of_all _ fun ω => (hs ω).isRightContinuous)⟩

end SimpleRule
end LevyIntegration.Noise
