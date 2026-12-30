module

public import LevyIntegration.Kernel.Ito
public import LevyIntegration.DaniellCalculus.Bracket

@[expose] public section

/-! # One version of the continuous covariation for all horizons -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

namespace GaussianWhite

/-- Spatial inner products give the time density simultaneously on all
horizons. Use zero for an entry only on exceptional sample paths. -/
def globalBracket (F : ι → Field d Ω) (ω : Ω) : Ito.Bracket ι := by
  classical
  refine ⟨volume,inferInstance,(fun i j =>
    if ∀ T, IntegrableOn (density (F i) (F j) ω) (Icc 0 T) volume then
      density (F i) (F j) ω else 0),?_⟩
  intro i j T
  split
  · rename_i h
    exact h T
  · exact integrableOn_zero

theorem globalBracket_spec [Countable ι] (hp : ∀ i, ξ.Predictable (F i))
    (he : ∀ i, LocallyFiniteEnergy (F i) P) :
    ∀ᵐ ω ∂P, ∀ i j, (globalBracket F ω).density i j = density (F i) (F j) ω ∧
      ∀ t : ℝ≥0, (globalBracket F ω).entry i j t = bracket (F i) (F j) t ω := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    bracket_density (hp i) (hp j) (he i) (he j) (Nat.cast_nonneg n)] with ω h
  have hi (T : ℝ) : IntegrableOn (density (F i) (F j) ω) (Icc 0 T) volume := by
    obtain ⟨n,hn⟩ := exists_nat_ge T
    exact (h n).1.mono_set (Icc_subset_Icc le_rfl hn)
  have hd : (globalBracket F ω).density i j = density (F i) (F j) ω := ite_eq_left hi
  refine ⟨hd,fun t => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
  have hu := (h n).2 t ⟨t.property,hn⟩
  rw [realPath,Real.toNNReal_coe] at hu
  rw [Ito.Bracket.entry,hd,hu]
  rfl

theorem globalBracket_represents [Fintype ι] (hp : ∀ i, ξ.Predictable (F i))
    (he : ∀ i, LocallyFiniteEnergy (F i) P)
    (hv : ∀ T, 0 < T → RawCovariationInMeasure P (vectorPath V) (continuousBracket T F)) :
    Ito.Bracket.Represents (globalBracket F) P (vectorPath V) := by
  intro T hT
  have h := hv T hT
  refine ⟨hT,h.measurable,h.cadlag,h.limit.congr_left fun n => ?_⟩
  filter_upwards [globalBracket_spec hp he,continuousBracket_spec hp he hT.le] with ω hg hc
  have ext (C D : ContinuousBracket ι T) (h₁ : C.clock = D.clock) (h₂ : C.density = D.density) :
      C = D := by
    cases C
    cases D
    cases h₁
    cases h₂
    rfl
  have e := ext (continuousBracket T F ω) ((globalBracket F ω).restrict T) rfl
    (funext fun i => funext fun j => (hc i j).1.trans (hg i j).1.symm)
  exact congrArg (fun C => bracketError T (vectorPath V ω) C n) e

end GaussianWhite

namespace KernelModel

variable {B : ξ.KernelModel}

def matrix (B : ξ.KernelModel) (F : ι → Field d Ω) := globalBracket (fun i => B.σ * F i)

theorem matrix_represents [Fintype ι] (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) :
    Ito.Bracket.Represents (B.matrix F) P (vectorPath V) :=
  globalBracket_represents (fun i => B.diffusion_pred.mul (hv i).predictable)
    (fun i => (hv i).locally.energy (hv i).predictable) (fun _ => rawCovariation hv hr)

end KernelModel
end LevyIntegration.Noise
