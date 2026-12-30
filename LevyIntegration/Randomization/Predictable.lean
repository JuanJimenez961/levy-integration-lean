module

public import LevyIntegration.Randomization.Triplet
public import LevyIntegration.Kernel.Laws

@[expose] public section

/-! # Local triplets parameterized by predictable data -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {p : ST d × Ω → α} {H : Field d Ω}

namespace Noise

/-- The σ-algebra of jointly measurable space–time events whose restrictions
to nonnegative times are predictable in time and Borel in space. -/
abbrev predictableSpace (ξ : Noise d P) : MeasurableSpace (ST d × Ω) :=
  inferInstance ⊓ MeasurableSpace.map
    (fun q : (ℝ≥0 × Ω) × Space d => (((q.1.1:ℝ),q.2),q.1.2))
    (ξ.F.predictable.prod (borel (Space d)))

theorem predictableSpace_iff :
    Measurable[ξ.predictableSpace] p ↔ Measurable p ∧
      Measurable[ξ.F.predictable.prod (borel (Space d))]
        (fun q : (ℝ≥0 × Ω) × Space d => p (((q.1.1 : ℝ),q.2),q.1.2)) :=
  ⟨fun h => ⟨fun _ hs => (h hs).1,fun _ hs => (h hs).2⟩,
    fun h _ hs => ⟨h.1 hs,h.2 hs⟩⟩

theorem predictable_iff_measurable : ξ.Predictable H ↔ Measurable[ξ.predictableSpace] H :=
  Iff.trans ⟨fun h => ⟨h.measurable,h.predictable⟩,fun h => ⟨h.1,h.2⟩⟩ predictableSpace_iff.symm

theorem predictable_mark_of_measurable (hp : Measurable[ξ.predictableSpace] p)
    {f : α → ℝ → ℝ} (hf : Measurable (uncurry f)) :
    ξ.RealPredictable (fun ω a => f (p (a.1,ω)) a.2) := by
  obtain ⟨hm,ht⟩ := predictableSpace_iff.mp hp
  refine ⟨hf.comp ((hm.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd),?_⟩
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  exact hf.comp ((ht.comp measurable_fst).prodMk measurable_snd)

end Noise

namespace LocalTriplet

variable (C : LocalTriplet α) (W : ξ.GaussianWhite) (hν : ξ.ν = reference)
    (hp : Measurable[ξ.predictableSpace] p)

def predictableModel : ξ.KernelModel where
  W := W
  b := C.b ∘ p
  σ := C.σ ∘ p
  K := fun ω a => C.jumps.sample (p (a.1,ω)) a.2
  drift_pred := predictable_iff_measurable.mpr (C.drift_meas.comp hp)
  diffusion_pred := predictable_iff_measurable.mpr (C.diffusion_meas.comp hp)
  mark_pred := predictable_mark_of_measurable hp C.jumps.sample_measurable
  levy q := by
    change (∫⁻ z, cutSquare (C.jumps.sample (p q) z) ∂ξ.ν) ≠ ∞
    rw [hν]
    exact C.jumps.sample_levy (p q)

theorem predictable_corrected (q : ST d × Ω) (h : ℝ) :
    (C.predictableModel W hν hp).driftAt q h = C.corrected (p q) h := by
  rw [KernelModel.driftAt,C.corrected_eq,hν]
  rfl

theorem predictable_rate (q : ST d × Ω) (h : ℝ) :
    (C.predictableModel W hν hp).rate q h = C.rate (p q) h := by
  rw [KernelModel.rate,predictable_corrected,C.rate_eq,KernelModel.jumpRate,hν]
  rfl

theorem predictable_daniell_criterion (hH : ξ.Predictable H) :
    (∃ I, (C.predictableModel W hν hp).Extension H I) ↔
      ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (H (y,ω)) ∂base d) ≠ ∞ := by
  rw [KernelModel.full_daniell_criterion _ hH]
  simp only [KernelModel.Admissible,KernelModel.mass,predictable_rate]

theorem predictable_process_criterion (hH : ξ.Predictable H) :
    (∃ X, (C.predictableModel W hν hp).IsProcess H X ∧ Adapted ξ.F X ∧
      (∀ ω, X 0 ω = 0) ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ τ, IsStoppingTime ξ.F τ →
        (C.predictableModel W hν hp).IsProcess (stopAt τ H) (stoppedProcess X τ)) ↔
    ∀ t, ∀ᵐ ω ∂P, (∫⁻ y, C.rate (p (y,ω)) (upTo t H (y,ω)) ∂base d) ≠ ∞ := by
  rw [KernelModel.full_process_criterion _ hH]
  simp only [KernelModel.LocallyAdmissible,KernelModel.Admissible,KernelModel.mass,predictable_rate]

end LocalTriplet
end LevyIntegration
