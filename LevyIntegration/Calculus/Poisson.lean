module

public import LevyIntegration.Calculus.Change
public import LevyIntegration.Quadratic.Poisson

@[expose] public section

/-! # Change of variables for drift and jump integrals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] {f : (ι → ℝ) → ℝ}
variable {Z : ℝ≥0 → Ω → ℝ} {D : Ω → ι → ι → ℝ → ℝ}

theorem gradient_admissible (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 1 f) :
    ξ.LocallyAdmissible (gradientField V f F) := by
  intro t
  obtain ⟨_,hi⟩ := ξ.jump_laws.gradient_local hp
    (fun i t => ⟨(hp i).upTo t,hv i t⟩) (fun i => (hv i).adapted (hp i))
    (ae_all_iff.mpr fun i => (hv i).cadlag (hp i) (hr i)) hf t
  exact hi.2.1

theorem jump_ito_process (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f)
    (hz : ξ.IsIntegralProcess (gradientField V f F) Z)
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      HasSum (fun s : Ioc 0 t => f (vectorPath V ω s) - f (leftLim (vectorPath V ω) s) -
        fderiv ℝ f (leftLim (vectorPath V ω) s) (vectorPath V ω s - leftLim (vectorPath V ω) s))
        (f (vectorPath V ω t) - f (vectorPath V ω 0) - realPath Z ω t) := by
  classical
  have ha (i) := (hv i).adapted (hp i)
  have hg := gradientField_predictable hp ha (hf.of_le (by norm_num))
  have he := ξ.jump_laws.changeOfVariables hp (fun i t => ⟨(hp i).upTo t,hv i t⟩) ha
    (ae_all_iff.mpr fun i => (hv i).cadlag (hp i) (hr i)) hf
    (fun t => ⟨hg.upTo t,hz t⟩) hzc (fun T _ => zeroBracket ι T)
    (fun _ => rawCovariation hp hv hr) (fun _ _ => rfl)
    (D := fun _ _ _ _ => 0) (fun _ _ => ae_of_all _ fun _ => rfl)
  filter_upwards [he] with ω hω
  intro t ht
  simpa [ChangeOfVariables,hessianIntegral,hessianIntegrand] using (hω t ht).2

theorem exists_jump_ito_process (hp : ∀ i, ξ.Predictable (F i))
    (hv : ∀ i, ξ.IsIntegralProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f) :
    ∃ Z, ξ.IsIntegralProcess (gradientField V f F) Z ∧ Adapted ξ.F Z ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HasSum (fun s : Ioc 0 t => f (vectorPath V ω s) - f (leftLim (vectorPath V ω) s) -
          fderiv ℝ f (leftLim (vectorPath V ω) s) (vectorPath V ω s - leftLim (vectorPath V ω) s))
          (f (vectorPath V ω t) - f (vectorPath V ω 0) - realPath Z ω t) := by
  have hd := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hg := gradientField_predictable hp (fun i => (hv i).adapted (hp i)) hd
  obtain ⟨Z,hz,ha,hc⟩ := (gradient_admissible hp hv hr hd).exists_cadlag hg
  exact ⟨Z,hz,ha,hc,jump_ito_process hp hv hr hf hz (ae_of_all _ fun ω => (hc ω).isRightContinuous)⟩

end LevyIntegration.Noise
