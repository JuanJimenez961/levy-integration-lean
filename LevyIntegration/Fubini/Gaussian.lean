module

public import LevyIntegration.Fubini.Predictable
public import LevyIntegration.Gaussian.Extension

@[expose] public section

/-! # Stochastic Fubini for Gaussian white noise -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

namespace GaussianWhite

open GaussianConstruction

private theorem realization (W : ξ.GaussianWhite) :
    ∃ V : Lp ℝ 2 ((base d).prod P) →L[ℝ] Lp ℝ 2 P, ∀ f : ξ.predictableL2,
      V f.val = W.op f := by
  let S := range fun f : ξ.predictableL2 => (f.val,W.op f)
  have hs : Matches S := by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact W.op.inner_map_map f g
  obtain ⟨V,hV⟩ := Fubini.operator hs
  exact ⟨V,fun f => hV _ ⟨f,rfl⟩⟩

/-- For each parameter the selected version is the white noise integral.
Its ordinary parameter integral is a version of the stochastic integral
of the integrated field. No restriction on the spatial support is used. -/
theorem fubini [SFinite ρ] (W : ξ.GaussianWhite) (hp : ξ.JointPredictable H)
    (hm : ∀ a, MemLp (H a) 2 ((base d).prod P))
    (hi : Integrable (fun a => (eLpNorm (H a) 2 ((base d).prod P)).toReal) ρ) :
    ∃ I : α → Ω → ℝ, Measurable (uncurry I) ∧
      (∀ a, W.Integral (H a) (I a)) ∧
      (∀ᵐ ω ∂P, Integrable (fun a => I a ω) ρ) ∧
      (∀ᵐ z ∂(base d).prod P, Integrable (fun a => H a z) ρ) ∧
      W.Integral (fun z => ∫ a, H a z ∂ρ) (fun ω => ∫ a, I a ω ∂ρ) := by
  have := ξ.isProbability
  obtain ⟨V,hV⟩ := W.realization
  obtain ⟨I,hI,he,hi',hu,f,hf,hg⟩ := exchange V hp.measurable hm hi
  refine ⟨I,hI,?_,hi',hu,hp.integral,⟨f,_,hp.integral,hf⟩,hf,?_⟩
  · intro a
    have ha := hp.section_predictable a
    let g : ξ.predictableL2 := ⟨(hm a).toLp (H a),H a,ha,(hm a).coeFn_toLp.symm⟩
    exact ⟨ha,g,(hm a).coeFn_toLp.symm,by rw [← hV g]; exact he a⟩
  · rw [← hV]
    exact hg

end GaussianWhite

end LevyIntegration.Noise
