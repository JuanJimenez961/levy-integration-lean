module

public import LevyIntegration.Kernel.Extension
public import LevyIntegration.Marked.Large
public import LevyIntegration.Marked.Orthogonal
public import LevyIntegration.Characteristics.Triplet

@[expose] public section

/-! # Canonical decomposition and local martingale properties for transformed marks -/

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
open ProbabilityTheory

theorem drift_predictable_time (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    Measurable[ξ.F.predictable] (uncurry (B.driftProcess H)) := by
  convert (B.drift_predictable hp).accumulated_value using 1
  funext z
  simp only [uncurry,driftProcess,driftValue,drift_upTo]

theorem drift_zero (B : ξ.KernelModel) (H : Field d Ω) (ω : Ω) : B.driftProcess H 0 ω = 0 := by
  have he := congrFun (B.drift_cumulative H ω) 0
  simpa [realPath,cumulative] using he

theorem LocallyAdmissible.drift_variation (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, BoundedVariationOn (fun t => B.driftProcess H t ω) (Icc 0 T) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => ha.drift_finite hp n] with ω h
  intro T
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have he (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      B.driftProcess H t ω = cumulative Prod.fst (base d)
        (fun y => B.drift (upTo n H) (y,ω)) t := by
    rw [← B.drift_cumulative,realPath,Real.toNNReal_coe,B.driftProcess_upTo H (ht.2.trans hn)]
  unfold BoundedVariationOn
  rw [eVariationOn.congr he]
  exact ((cumulative_variation measurable_fst (h n) T).trans_lt ENNReal.ofReal_lt_top).ne

def truncated (B : ξ.KernelModel) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :=
  X - (B.driftProcess H + ξ.largeProcess (scaleMark H B.K))

theorem IsProcess.truncated_split (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ Z M, B.W.IsProcess (B.σ*H) Z ∧ (∀ ω, Continuous (fun t => Z t ω)) ∧
      ξ.IsLocalMarkedIntegral (clipped (scaleMark H B.K)) M ∧
      B.truncated H X = Z + M := by
  have hp := hx.predictable
  obtain ⟨Z,N,hz,hc,hn,_,hj,hy⟩ := hx.locally.components hp
  have hd := hx.locally.drift_continuous hp
  have he := hx.indistinguishable hy hr ((hd.and hj).mono fun ω h t =>
    (((hc ω).add h.1).continuousWithinAt).add (h.2.1.isRightContinuous t))
  let R := scaleMark H B.K
  have hl := (B.mark_pred.scaleMark hp).large_paths (hx.locally.marks hp)
  have hm : ξ.IsLocalMarkedIntegral (clipped R) (N - ξ.largeProcess R) := by
    refine IsLocalMarkedIntegral.of_values (B.mark_pred.scaleMark hp).clipped ?_ ?_
    · intro t
      simpa only [clipped_upTo,Pi.sub_apply,largeProcess] using (hn t).small
    filter_upwards [hj,hl] with ω h h'
    exact (h.1.sub h'.1).isRightContinuous
  refine ⟨Z,B.truncated H X-Z,hz,hc,hm.congr ?_,(add_sub_cancel _ _).symm⟩
  filter_upwards [he] with ω h t
  simp only [truncated,Pi.sub_apply,Pi.add_apply,h,R]
  abel

theorem IsProcess.local_square (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun M => Martingale M ξ.F P ∧ ∀ t, MemLp (M t) 2 P) ξ.F (B.truncated H X) P := by
  obtain ⟨Z,M,hz,hc,hm,he⟩ := hx.truncated_split hr
  rw [he]
  exact (hz.joint_local (ae_of_all _ fun ω => (hc ω).isRightContinuous) hm).1

theorem IsProcess.decomposition (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.TruncatedDecomposition X (B.driftProcess H) := by
  have hp := hx.predictable
  have hm := B.mark_pred.scaleMark hp
  have ha := hx.locally.marks hp
  refine ⟨hx.adapted,hx.cadlag hr,B.drift_predictable_time hp,B.drift_zero H,
    hx.locally.drift_continuous hp,hx.locally.drift_variation hp,
    ξ.largeProcess (scaleMark H B.K),hm.large_adapted ha,?_,(hx.local_square hr).left⟩
  filter_upwards [hm.large_paths ha,hm.large_variation ha,hm.large_hasSum ha (hx.jumps hr)]
    with ω hc hv hj
  exact ⟨hc.1,fun t => ⟨hv t,hj t⟩⟩

end KernelModel
end LevyIntegration.Noise
