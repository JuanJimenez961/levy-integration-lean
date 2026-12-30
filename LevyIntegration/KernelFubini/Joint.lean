module

public import LevyIntegration.KernelFubini.Truncation
public import LevyIntegration.Fubini.Localization

@[expose] public section

/-! # Joint predictability of scaled fields and marks -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open GaussianWhite
variable {R S : MarkField d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {ω : Ω} {q : ST d × Ω}
variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α} {V : α → Field d Ω}

theorem JointPredictable.mul_left (hp : ξ.JointPredictable V) (hh : ξ.Predictable H) :
    ξ.JointPredictable (fun a => H * V a) :=
  ⟨(hh.measurable.comp measurable_snd).mul hp.measurable,
    (hh.predictable.comp measurable_snd).mul hp.predictable⟩

theorem JointPredictable.scaleMark (hp : ξ.JointPredictable V) (hr : ξ.RealPredictable R) :
    ξ.JointMarked (fun a => Noise.scaleMark (V a) R) :=
  ⟨(hp.measurable.comp (measurable_fst.prodMk
    (measurable_snd.snd.fst.prodMk measurable_snd.fst))).mul (hr.measurable.comp measurable_snd),
    (hp.predictable.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hr.predictable.comp measurable_snd)⟩

omit m in
theorem integral_scaleMark (ρ : Measure α) (V : α → Field d Ω) (R : MarkField d Ω) :
    (fun ω z => ∫ a, scaleMark (V a) R ω z ∂ρ) = scaleMark (fun p => ∫ a, V a p ∂ρ) R := by
  funext ω z
  simp only [scaleMark,integral_mul_const]

omit m in
theorem integral_mul_field (ρ : Measure α) (V : α → Field d Ω) (H : Field d Ω) :
    (fun p => ∫ a, (H * V a) p ∂ρ) = H * (fun p => ∫ a, V a p ∂ρ) := by
  funext p
  simp only [Pi.mul_apply,integral_const_mul]

theorem JointPredictable.drift_fubini [SFinite ρ] (hp : ξ.JointPredictable V)
    (hh : ξ.Predictable H) (hi : ∀ᵐ ω ∂P,
      Integrable (fun p : α × ST d => H (p.2,ω)*V p.1 (p.2,ω)) (ρ.prod (base d))) :
    Measurable (fun p : α × Ω => ∫ y, H (y,p.2)*V p.1 (y,p.2) ∂base d) ∧
    ∀ᵐ ω ∂P, Integrable (fun a => ∫ y, H (y,ω)*V a (y,ω) ∂base d) ρ ∧
      Integrable (fun y => H (y,ω)*∫ a, V a (y,ω) ∂ρ) (base d) ∧
      (∫ a, ∫ y, H (y,ω)*V a (y,ω) ∂base d ∂ρ) =
        ∫ y, H (y,ω)*∫ a, V a (y,ω) ∂ρ ∂base d := by
  have h := Noise.drift_fubini (hp.mul_left hh) (ρ := ρ) (c := 1)
    (by simpa only [one_mul,Pi.mul_apply] using hi)
  simpa only [Pi.mul_apply,one_mul,integral_const_mul] using h

end LevyIntegration.Noise
