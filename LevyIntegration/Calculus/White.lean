module

public import LevyIntegration.Calculus.Change
public import LevyIntegration.Quadratic.White

@[expose] public section

/-! # Continuous change of variables for white and spatially colored noise -/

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

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {D : Set (Space d)}

def covariationDensity (F : ι → Field d Ω) (ω : Ω) (i j : ι) := density (F i) (F j) ω

theorem gradient_finite (hv : ∀ i, W.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 1 f) :
    LocallyFiniteEnergy (gradientField V f F) P := by
  intro t
  obtain ⟨_,hi⟩ := W.laws.gradient_local (fun i => (hv i).predictable)
    (fun i => (hv i).value) (fun i => (hv i).adapted)
    (ae_all_iff.mpr fun i => ((hv i).continuous (hr i)).mono fun _ h => h.isCadlag) hf t
  exact hi.finite

variable [DecidableEq ι]

theorem ito_process (hv : ∀ i, W.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f)
    (hz : W.IsProcess (gradientField V f F) Z)
    (hzc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      HessianIntegrable (vectorPath V ω) f (covariationDensity F ω) t ∧
      f (vectorPath V ω t) = f (vectorPath V ω 0) + realPath Z ω t +
        hessianIntegral (vectorPath V ω) f (covariationDensity F ω) t := by
  have hd (T : ℝ) (hT : 0 < T) :
      ∀ᵐ ω ∂P, (continuousBracket T F ω).density = covariationDensity F ω := by
    filter_upwards [continuousBracket_spec (fun i => (hv i).predictable)
      (fun i => (hv i).finite) hT.le] with ω hω
    exact funext fun i => funext fun j => (hω i j).1
  have he := W.laws.changeOfVariables (μ := fun _ => volume) (fun i => (hv i).predictable)
    (fun i => (hv i).value) (fun i => (hv i).adapted)
    (ae_all_iff.mpr fun i => ((hv i).continuous (hr i)).mono fun _ h => h.isCadlag) hf hz.value hzc
    (fun T => continuousBracket T F) (fun _ => rawCovariation hv hr) (fun _ _ => rfl) hd
  filter_upwards [he,vectorPath_continuous hv hr] with ω hω hc
  intro t ht
  obtain ⟨hi,hs⟩ := hω t ht
  refine ⟨hi,?_⟩
  have hl (s : ℝ) : leftLim (vectorPath V ω) s = vectorPath V ω s :=
    leftLim_eq_of_tendsto (hc.continuousWithinAt.tendsto)
  have ht' := hs.tsum_eq
  simp [hl] at ht'
  linarith

theorem exists_ito_process (hv : ∀ i, W.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f) :
    ∃ Z, W.IsProcess (gradientField V f F) Z ∧ Adapted ξ.F Z ∧
      (∀ ω, Continuous (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity F ω) t ∧
        f (vectorPath V ω t) = f (vectorPath V ω 0) + realPath Z ω t +
          hessianIntegral (vectorPath V ω) f (covariationDensity F ω) t := by
  have hd := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hp := gradientField_predictable (fun i => (hv i).predictable) (fun i => (hv i).adapted) hd
  obtain ⟨Z,hz,ha,_,hc⟩ := W.exists_continuous hp (gradient_finite hv hr hd)
  exact ⟨Z,hz,ha,hc,ito_process hv hr hf hz (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt)⟩

/-- Each coordinate may have its own spatial kernel. The effective white
integrands are the convolved fields. -/
theorem colored_ito_process {κ : ι → Space d → ℝ}
    (hv : ∀ i, W.IsColoredProcess (κ i) (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hf : ContDiff ℝ 2 f) :
    ∃ Z, W.IsProcess (gradientField V f (fun i => color (κ i) (F i))) Z ∧ Adapted ξ.F Z ∧
      (∀ ω, Continuous (fun t => Z t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
        HessianIntegrable (vectorPath V ω) f (covariationDensity (fun i => color (κ i) (F i)) ω) t ∧
        f (vectorPath V ω t) = f (vectorPath V ω 0) + realPath Z ω t +
          hessianIntegral (vectorPath V ω) f (covariationDensity (fun i => color (κ i) (F i)) ω) t :=
  exists_ito_process (fun i => (hv i).process) hr hf

end GaussianWhite
end LevyIntegration.Noise
