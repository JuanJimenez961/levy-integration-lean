module

public import LevyIntegration.KernelFubini.Joint
public import LevyIntegration.Kernel.Laws

@[expose] public section

/-! # Stochastic Fubini with predictable drift, diffusion and jump kernel -/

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
variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α} {V : α → Field d Ω}

/-- Sufficient hypotheses for Fubini. The compensated mark R is shared
across parameters. Both square integrals use the integral of the norm
over parameters, allowing an infinite parameter measure. -/
structure FubiniConditions (B : ξ.KernelModel) (ρ : Measure α)
    (V : α → Field d Ω) (R : MarkField d Ω) : Prop where
  truncation : B.Truncation R
  drift : ∀ a, ∀ᵐ ω ∂P, Integrable (fun y => B.adjusted R (y,ω) * V a (y,ω)) (base d)
  drift_prod : ∀ᵐ ω ∂P, Integrable
    (fun p : α × ST d => B.adjusted R (p.2,ω) * V p.1 (p.2,ω)) (ρ.prod (base d))
  small : ∀ a, MemLp (uncurry (scaleMark (V a) R)) 2 (P.prod ξ.intensity)
  small_norm : Integrable
    (fun a => (eLpNorm (uncurry (scaleMark (V a) R)) 2 (P.prod ξ.intensity)).toReal) ρ
  large : ∀ a, Integrable (uncurry (scaleMark (V a) (B.K-R))) (P.prod ξ.intensity)
  large_prod : Integrable (uncurry fun a => uncurry (scaleMark (V a) (B.K-R)))
    (ρ.prod (P.prod ξ.intensity))
  gaussian : ∀ a, MemLp (B.σ * V a) 2 ((base d).prod P)
  gaussian_norm : Integrable (fun a => (eLpNorm (B.σ * V a) 2 ((base d).prod P)).toReal) ρ

variable [SFinite ρ]

theorem fubini (hp : ξ.JointPredictable V) (h : B.FubiniConditions ρ V R) :
    HasFubini ρ P B.IsIntegral V := by
  obtain ⟨hD,hd⟩ := hp.drift_fubini h.truncation.adjusted_predictable h.drift_prod
  obtain ⟨M,hM,hm,im,_,hf,hi⟩ :=
    compensated_fubini (hp.scaleMark h.truncation.predictable) h.small h.small_norm
  have hlp : ξ.RealPredictable (B.K-R) := B.mark_pred.difference h.truncation.predictable
  obtain ⟨L,hL,hl,il,hf',hl'⟩ := sample_fubini (hp.scaleMark hlp) h.large h.large_prod
  obtain ⟨Z,hZ,hz,iz,_,hg⟩ := B.W.fubini (hp.mul_left B.diffusion_pred)
    h.gaussian h.gaussian_norm
  let D := fun a ω => ∫ y, B.adjusted R (y,ω) * V a (y,ω) ∂base d
  let I := fun a ω => D a ω + L a ω + M a ω + Z a ω
  refine ⟨I,((hD.add hL).add hM).add hZ,fun a => ?_,?_,?_⟩
  · apply (h.truncation.integral_L2 (hp.section_predictable a) (hm a) (h.small a)
      (h.large a) (h.drift a) (hz a)).congr
    filter_upwards [hl a] with ω hω
    simp only [I,D,hω]
  · filter_upwards [hd,il,im,iz] with ω h₁ h₂ h₃ h₄ using ((h₁.1.add h₂).add h₃).add h₄
  let K := fun p => ∫ a, V a p ∂ρ
  rw [integral_scaleMark] at hi
  rw [integral_mul_field] at hg
  have h₁ : MemLp (uncurry (scaleMark K R)) 2 (P.prod ξ.intensity) := by
    unfold K
    rw [← integral_scaleMark]
    exact hf
  have h₂ : Integrable (uncurry (scaleMark K (B.K-R))) (P.prod ξ.intensity) := by
    unfold K
    rw [← integral_scaleMark]
    exact hf'
  have h₃ : (fun ω => ∫ a, L a ω ∂ρ) =ᵐ[P]
      fun ω => ∫ z, scaleMark K (B.K-R) ω z ∂ξ.N ω := by
    simpa only [scaleMark,K,integral_mul_const] using hl'
  apply (h.truncation.integral_L2 hp.integral hi h₁ h₂ (hd.mono fun _ hω => hω.2.1) hg).congr
  filter_upwards [hd,il,im,iz,h₃] with ω hω hL' hM' hZ' he
  have hd' : Integrable (fun a => D a ω) ρ := hω.1
  have ed : (∫ a, D a ω ∂ρ) = ∫ y, B.adjusted R (y,ω) * K (y,ω) ∂base d := hω.2.2
  have hdl : Integrable (fun a => D a ω + L a ω) ρ := hd'.add hL'
  have hdlm : Integrable (fun a => D a ω + L a ω + M a ω) ρ := hdl.add hM'
  unfold I
  rw [integral_add hdlm hZ',integral_add hdl hM',
    integral_add hd' hL',ed,he]

theorem local_fubini (hp : ξ.JointPredictable V) {A : ℕ → Set Ω}
    {U : ℕ → α → Field d Ω} {F : ℕ → MarkField d Ω}
    (hm : ∀ n, MeasurableSet (A n)) (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n)
    (he : ∀ n, ∀ ω ∈ A n, ∀ a y, U n a (y,ω) = V a (y,ω))
    (hv : ∀ n, ξ.JointPredictable (U n))
    (hi : ∀ n, B.FubiniConditions ρ (U n) (F n)) : HasFubini ρ P B.IsIntegral V :=
  B.laws.local_fubini_field (cost := B.rate)
    (fun h => h.admissible) (fun hp ha => B.exists_integral hp ha)
    hp hm ha he (fun n => fubini (hv n) (hi n))

end KernelModel
end LevyIntegration.Noise
