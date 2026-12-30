module

public import LevyIntegration.Kernel.Drift
public import LevyIntegration.Regularity.Process

@[expose] public section

/-! # Construction of the kernel integral process and regularity of the simple rule -/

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

structure IsProcess (B : ξ.KernelModel) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  predictable : ξ.Predictable H
  value : ∀ t, B.IsIntegral (upTo t H) (X t)

theorem IsProcess.locally (hx : B.IsProcess H X) : B.LocallyAdmissible H :=
  fun t => (hx.value t).admissible

theorem IsProcess.unique (hx : B.IsProcess H X) (hy : B.IsProcess H Y) (t : ℝ≥0) :
    X t =ᵐ[P] Y t := (hx.value t).unique (hy.value t)

theorem IsProcess.indistinguishable (hx : B.IsProcess H X) (hy : B.IsProcess H Y)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := rightContinuous_ae_eq (hx.unique hy) hr hs

theorem LocallyAdmissible.components (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ∃ (Z M : ℝ≥0 → Ω → ℝ), B.W.IsProcess (B.σ * H) Z ∧
      (∀ ω, Continuous (fun t => Z t ω)) ∧
      (∀ t, ξ.MarkedJump (markUpTo t (scaleMark H B.K)) (M t)) ∧
      Adapted ξ.F M ∧ (∀ᵐ ω ∂P, IsCadlag (fun t => M t ω) ∧
        ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => M s ω) (𝓝[<] t)
          (𝓝 (M t ω - sliceValue (ξ.N ω) (scaleMark H B.K ω) t))) ∧
      B.IsProcess H (Z + B.driftProcess H + M) := by
  obtain ⟨Z,hz,_,_,hc⟩ := B.W.exists_continuous (B.diffusion_pred.mul hp) (ha.energy hp)
  obtain ⟨M,hm,had,hj⟩ := (B.mark_pred.scaleMark hp).markedJump_process (ha.marks hp)
  refine ⟨Z,M,hz,hc,hm,had,hj.mono fun _ h => h.2,hp,fun t =>
    ⟨hp.upTo t,ha t,M t,Z t,?_,?_,?_⟩⟩
  · rw [scaleMark_upTo]
    exact hm t
  · rw [← upTo_mul_right]
    exact hz.value t
  · exact ae_of_all _ fun ω => by simp only [Pi.add_apply,driftProcess]; abel

theorem LocallyAdmissible.exists_cadlag (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ∃ X, B.IsProcess H X ∧ Adapted ξ.F X ∧ ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
  obtain ⟨Z,M,hz,hc,_,had,hj,hx⟩ := ha.components hp
  refine ⟨_,hx,(hz.adapted.add (B.drift_adapted hp)).add had,?_⟩
  filter_upwards [ha.drift_continuous hp,hj] with ω hd hm
  exact ((hc ω).add hd).isCadlag.add hm.1

theorem IsProcess.adapted (hx : B.IsProcess H X) : Adapted ξ.F X := by
  let _ := ξ.complete
  obtain ⟨Y,hy,ha,_⟩ := hx.locally.exists_cadlag hx.predictable
  intro t E hE
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((ha t) hE)
    (EventuallyEq.preimage (hx.unique hy t) E)

theorem IsProcess.jumps (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (scaleMark H B.K ω) t)) := by
  obtain ⟨Z,M,_,hc,_,_,hj,hy⟩ := hx.locally.components hx.predictable
  have hd := hx.locally.drift_continuous hx.predictable
  have he := hx.indistinguishable hy hr ((hd.and hj).mono fun ω h t =>
    (((hc ω).add h.1).continuousWithinAt).add (h.2.1.isRightContinuous t))
  filter_upwards [hd,hj,he] with ω h hM heq
  intro t ht
  have hu := (((hc ω).add h).continuousWithinAt (s := Iio t) (x := t)).tendsto.add (hM.2 t ht)
  simpa only [heq,Pi.add_apply,add_sub_assoc] using hu

theorem regular (B : ξ.KernelModel) (hw : B.FiniteWindows) : (B.rule hw).Regular := by
  refine ⟨B.continuous hw,B.local_rule hw,?_⟩
  intro S hs t I hi
  let _ := ξ.complete
  obtain ⟨X,hx,ha,_⟩ := (hw.simple hs).locally.exists_cadlag hs.1
  intro E hE
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((ha t) hE)
    (EventuallyEq.preimage ((show B.IsIntegral _ I from hi).unique (hx.value t)) E)

end KernelModel
end LevyIntegration.Noise
