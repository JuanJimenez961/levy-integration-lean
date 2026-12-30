module

public import LevyIntegration.Kernel.Process

@[expose] public section

/-! # Identification of the continuous and jump contributions to quadratic variation -/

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

def quadraticVariation (B : ξ.KernelModel) (H : Field d Ω) :=
  realPath (bracket (B.σ * H) (B.σ * H)) + ξ.markVariation (scaleMark H B.K)

theorem LocallyAdmissible.continuous_grid (ha : B.LocallyAdmissible H)
    (hp : ξ.Predictable H) (hz : B.W.IsProcess (B.σ * H) X)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (hT : 0 < T) :
    GridVariation P T (realPath (X + B.driftProcess H))
      (realPath (bracket (B.σ * H) (B.σ * H))) := by
  let _ := ξ.isProbability
  have hg := hz.gridVariation (ae_of_all _ fun ω _ => (hc ω).continuousWithinAt) hT
  refine gridVariation_of_subseq
    (fun _ => (hz.adapted.add (B.drift_adapted hp)).measurable.aemeasurable)
    (fun _ => (bracket_adapted hz.predictable hz.predictable).measurable.aemeasurable) ?_
  intro k hk
  obtain ⟨l,hl,hu⟩ := hg.extract hk
  refine ⟨l,hl,?_⟩
  filter_upwards [hu,ha.drift_gridBV hp hT,ha.drift_continuous hp] with ω h hb hd
  have hx : ContinuousOn (realPath X ω) (Icc 0 T) :=
    ((hc ω).comp continuous_real_toNNReal).continuousOn
  have hD : ContinuousOn (realPath (B.driftProcess H) ω) (Icc 0 T) :=
    (hd.comp continuous_real_toNNReal).continuousOn
  have he := prefixError_add hT (hk.comp hl) hx hb
    (A := realPath (bracket (B.σ * H) (B.σ * H)) ω) h (hb.prefix_zero hT hD (hk.comp hl))
  rw [add_zero] at he
  exact he

theorem IsProcess.gridVariation (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hT : 0 < T) :
    GridVariation P T (realPath X) (B.quadraticVariation H) := by
  have hp := hx.predictable
  obtain ⟨Z,M,hz,hc,hm,_,hj,hy⟩ := hx.locally.components hp
  have hd := hx.locally.drift_continuous hp
  have he := hx.indistinguishable hy hr ((hd.and hj).mono fun ω h t =>
    (((hc ω).add h.1).continuousWithinAt).add (h.2.1.isRightContinuous t))
  have h := (B.mark_pred.scaleMark hp).marked_grid hm
    (hj.mono fun _ g => g.1.isRightContinuous) hT (hx.locally.continuous_grid hp hz hc hT)
    (hd.mono fun ω g => (hc ω).add g)
    (fun _ => (hz.adapted.add (B.drift_adapted hp)).measurable.aemeasurable)
    (fun _ => (bracket_adapted hz.predictable hz.predictable).measurable.aemeasurable)
  unfold GridVariation at h ⊢
  apply h.congr_left
  intro n
  filter_upwards [he] with ω hω
  change prefixError T _ (B.quadraticVariation H ω) n =
    prefixError T (realPath X ω) (B.quadraticVariation H ω) n
  have e : realPath X ω = realPath (Z + B.driftProcess H + M) ω := funext fun _ => hω _
  rw [e]

end KernelModel
end LevyIntegration.Noise
