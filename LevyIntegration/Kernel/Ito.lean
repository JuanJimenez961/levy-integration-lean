module

public import LevyIntegration.Kernel.Matrix
public import LevyIntegration.Calculus.Change

@[expose] public section

/-! # Jacod–Shiryaev formula with arbitrary predictable coefficients -/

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
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] {f : (ι → ℝ) → ℝ} {Z : ℝ≥0 → Ω → ℝ}

/-- Density with respect to time of the continuous matrix bracket. -/
def covariationDensity (B : ξ.KernelModel) (F : ι → Field d Ω) (ω : Ω) (i j : ι) :=
  density (B.σ * F i) (B.σ * F j) ω

theorem gradient_admissible (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 1 f) :
    B.LocallyAdmissible (gradientField V f F) := by
  intro t
  obtain ⟨_,hi⟩ := B.laws.gradient_local (fun i => (hv i).predictable)
    (fun i => (hv i).value) (fun i => (hv i).adapted)
    (ae_all_iff.mpr fun i => (hv i).cadlag (hr i)) hf t
  exact hi.admissible

variable [DecidableEq ι]

theorem ito_process (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f)
    (hz : B.IsProcess (gradientField V f F) Z)
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      HessianIntegrable (vectorPath V ω) f (B.covariationDensity F ω) t ∧
      ChangeOfVariables (vectorPath V ω) f (B.covariationDensity F ω) (realPath Z ω) t := by
  refine B.laws.changeOfVariables (fun i => (hv i).predictable)
    (fun i => (hv i).value) (fun i => (hv i).adapted)
    (ae_all_iff.mpr fun i => (hv i).cadlag (hr i)) hf hz.value hzc
    (fun T => B.continuousBracket T F) (fun _ => rawCovariation hv hr) (fun _ _ => rfl) ?_
  intro T hT
  filter_upwards [continuousBracket_spec hv hT.le] with ω hω
  exact funext fun i => funext fun j => (hω i j).1

/-- For a finite family of integrals choose a single càdlàg process for
the gradient integral. On a common event, at every time, the sum of the
nonlinear jump remainders is the increment of f minus this integral and
the continuous Hessian correction. -/
theorem exists_ito_process (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f) :
    ∃ Z, B.IsProcess (gradientField V f F) Z ∧ Adapted ξ.F Z ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (B.covariationDensity F ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (B.covariationDensity F ω) (realPath Z ω) t := by
  have hd := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hp := gradientField_predictable (fun i => (hv i).predictable) (fun i => (hv i).adapted) hd
  obtain ⟨Z,hz,ha,_,hc,_⟩ := (B.full_process_criterion hp).mpr (gradient_admissible hv hr hd)
  exact ⟨Z,hz,ha,hc,ito_process hv hr hf hz (ae_of_all _ fun ω => (hc ω).isRightContinuous)⟩

/-- Formulation starting with predictable locally admissible fields, without
supplying processes, covariations, gradient integrals or convergence assumptions. -/
theorem ito_of_fields (B : ξ.KernelModel) (hp : ∀ i, ξ.Predictable (F i))
    (ha : ∀ i, B.LocallyAdmissible (F i)) (hf : ContDiff ℝ 2 f) :
    ∃ V Z, (∀ i, B.IsProcess (F i) (V i) ∧ ∀ ω, IsCadlag (fun t => V i t ω)) ∧
      B.IsProcess (gradientField V f F) Z ∧ (∀ ω, IsCadlag (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (B.covariationDensity F ω) t ∧
        ChangeOfVariables (vectorPath V ω) f (B.covariationDensity F ω) (realPath Z ω) t := by
  choose V hv _ _ hc _ using fun i => (B.full_process_criterion (hp i)).mpr (ha i)
  obtain ⟨Z,hz,_,hd,he⟩ := exists_ito_process hv
    (fun i => ae_of_all _ fun ω => (hc i ω).isRightContinuous) hf
  exact ⟨V,Z,fun i => ⟨hv i,hc i⟩,hz,hd,he⟩

end KernelModel
end LevyIntegration.Noise
