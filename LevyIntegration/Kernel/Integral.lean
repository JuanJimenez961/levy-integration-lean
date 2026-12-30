module

public import LevyIntegration.Kernel.Difference
public import LevyIntegration.Rules.Laws

@[expose] public section

/-! # Lévy–Itô integral with varying predictable coefficients -/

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

/-- The canonical decomposition, with all three components allowed to
depend on the common past. The driver drift is replaced by the local one. -/
structure IsIntegral (B : ξ.KernelModel) (H : Field d Ω) (I : Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  admissible : B.Admissible H
  split : ∃ M Z, ξ.MarkedJump (scaleMark H B.K) M ∧ B.W.LocalIntegral (B.σ * H) Z ∧
    I =ᵐ[P] B.driftValue H + M + Z

theorem exists_integral (B : ξ.KernelModel) (hp : ξ.Predictable H) (ha : B.Admissible H) :
    ∃ I, B.IsIntegral H I := by
  obtain ⟨_,hr,hg⟩ := (B.admissible_iff hp).mp ha
  obtain ⟨M,hM⟩ := (B.mark_pred.scaleMark hp).exists_markedJump hr
  obtain ⟨Z,hZ⟩ := B.W.exists_local (B.diffusion_pred.mul hp) hg
  exact ⟨_,hp,ha,M,Z,hM,hZ,EventuallyEq.rfl⟩

theorem IsIntegral.congr (hi : B.IsIntegral H I) (he : I =ᵐ[P] J) :
    B.IsIntegral H J := by
  obtain ⟨M,Z,hm,hz,h⟩ := hi.split
  exact ⟨hi.predictable,hi.admissible,M,Z,hm,hz,he.symm.trans h⟩

theorem IsIntegral.measurable (hi : B.IsIntegral H I) : AEMeasurable I P := by
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  exact (((B.driftValue_meas hi.predictable).aemeasurable.add hm.measurable).add
    hz.aemeasurable).congr he.symm

theorem IsIntegral.agree (hi : B.IsIntegral H I) (hj : B.IsIntegral G J) :
    ∀ᵐ ω ∂P, (∀ y, H (y,ω) = G (y,ω)) → I ω = J ω := by
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  obtain ⟨N,U,hn,hu,hf⟩ := hj.split
  filter_upwards [he,hf,hm.agree hn,hz.locality hu] with ω hi hj h₁ h₂ h
  have hm' := h₁ (by funext a; simp only [scaleMark,h])
  have hz' := h₂ (ae_of_all _ fun _ => by simp only [Pi.mul_apply,h])
  simp only [hi,hj,Pi.add_apply,hm',hz',driftValue,drift,h]

theorem IsIntegral.unique (hi : B.IsIntegral H I) (hj : B.IsIntegral H J) :
    I =ᵐ[P] J := (hi.agree hj).mono fun _ h => h fun _ => rfl

theorem IsIntegral.sub (hi : B.IsIntegral H I) (hj : B.IsIntegral G J) :
    B.IsIntegral (H-G) (I-J) := by
  obtain ⟨M,Z,hm,hz,he⟩ := hi.split
  obtain ⟨N,U,hn,hu,hf⟩ := hj.split
  refine ⟨hi.predictable.sub hj.predictable,hi.admissible.sub hj.admissible
    hi.predictable hj.predictable,?_⟩
  rw [scaleMark_sub,mul_sub]
  refine ⟨_,_,hm.sub hn,hz.sub hu,?_⟩
  filter_upwards [he,hf,hi.admissible,hj.admissible] with ω hI hJ hH hG
  simp only [Pi.sub_apply,Pi.add_apply,hI,hJ,(B.difference hi.predictable hj.predictable hH hG).2]
  abel

/-- Use the canonical integral on simple fields, then take the full
Daniell extension in the original field variable. -/
def rule (B : ξ.KernelModel) (hw : B.FiniteWindows) : ξ.SimpleRule where
  value := B.IsIntegral
  exists_value _ hs := B.exists_integral hs.1 (hw.simple hs)
  measurable _ hi := hi.measurable
  unique _ hi hj := hi.unique hj
  sub _ _ hi hj := hi.sub hj

theorem local_rule (B : ξ.KernelModel) (hw : B.FiniteWindows) : (B.rule hw).Local := by
  intro S _ I hi E hE he
  have h₀ : B.IsIntegral 0 0 := (B.rule hw).value_zero
  have h : B.IsIntegral S I := hi
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae (h.agree h₀)] with ω hω hu
  exact hu (he ω hω)

end KernelModel
end LevyIntegration.Noise
