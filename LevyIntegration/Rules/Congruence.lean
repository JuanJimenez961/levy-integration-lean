module

public import LevyIntegration.Gaussian.Complete

@[expose] public section

/-! # Transport between rules with equivalent simple values -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {E : ξ.SimpleRule}

/-- Only the values on simple tests enter the mean and extension. -/
def SameTests (D E : ξ.SimpleRule) : Prop :=
  ∀ S : Field d Ω, ξ.SimpleField S → ∀ {I}, D.value S I ↔ E.value S I

theorem SameTests.mean (h : D.SameTests E) (H : Field d Ω) : D.mean H = E.mean H := by
  unfold SimpleRule.mean
  refine iSup_congr fun S => iSup_congr fun hs => iSup_congr fun _ =>
    iSup_congr fun I => ?_
  rw [h S hs]

theorem SameTests.outerMean (h : D.SameTests E) (H : Field d Ω) :
    D.outerMean H = E.outerMean H := by
  simp only [SimpleRule.outerMean,h.mean]

theorem SameTests.integrable (h : D.SameTests E) (H : Field d Ω) :
    D.DaniellIntegrable H ↔ E.DaniellIntegrable H := by
  simp only [DaniellIntegrable,h.outerMean]

theorem SameTests.extension (h : D.SameTests E) (H : Field d Ω) (I : Ω → ℝ) :
    D.Extension H I ↔ E.Extension H I := by
  constructor
  · rintro ⟨S,K,hs,hk,ht,hl⟩
    exact ⟨S,K,hs,fun n => (h _ (hs n)).mp (hk n),by simpa only [h.outerMean] using ht,hl⟩
  · rintro ⟨S,K,hs,hk,ht,hl⟩
    exact ⟨S,K,hs,fun n => (h _ (hs n)).mpr (hk n),by simpa only [h.outerMean] using ht,hl⟩

end SimpleRule
end LevyIntegration.Noise
