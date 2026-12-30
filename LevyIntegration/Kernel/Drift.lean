module

public import LevyIntegration.Kernel.Upper
public import LevyIntegration.Characteristics.Variation
public import LevyIntegration.Color.Restriction
public import LevyIntegration.Estimates.PowerMartingale

@[expose] public section

/-! # The continuous finite variation part of the kernel integral -/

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

def driftProcess (B : ξ.KernelModel) (H : Field d Ω) (t : ℝ≥0) :=
  B.driftValue (upTo t H)

theorem drift_upTo (B : ξ.KernelModel) (H : Field d Ω) (t : ℝ≥0) :
    B.drift (upTo t H) = upTo t (B.drift H) := by
  funext q
  simp only [drift,upTo,indicator]
  split <;> simp

omit m in
theorem scaleMark_upTo (H : Field d Ω) (R : MarkField d Ω) (t : ℝ≥0) :
    scaleMark (upTo t H) R = markUpTo t (scaleMark H R) := by
  funext ω a
  simp only [scaleMark,markUpTo,markTime,upTo,indicator,mem_preimage,mem_Ioc,mem_ofPred_eq]
  split <;> simp

theorem drift_adapted (B : ξ.KernelModel) (hp : ξ.Predictable H) :
    Adapted ξ.F (B.driftProcess H) := by
  intro t
  unfold driftProcess driftValue
  rw [B.drift_upTo]
  have hm := (B.drift_predictable hp).measurable_upTo t
  let : MeasurableSpace Ω := ξ.F t
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem drift_cumulative (B : ξ.KernelModel) (H : Field d Ω) (ω : Ω) :
    realPath (B.driftProcess H) ω = cumulative Prod.fst (base d) (fun y => B.drift H (y,ω)) := by
  funext t
  rw [realPath,driftProcess,driftValue,B.drift_upTo,cumulative,← timeInterval_toNNReal t,
    ← integral_indicator (measurable_fst measurableSet_Ioc)]
  rfl

theorem driftProcess_upTo (B : ξ.KernelModel) (H : Field d Ω) {s t : ℝ≥0} (h : s ≤ t) :
    B.driftProcess (upTo t H) s = B.driftProcess H s := by
  rw [driftProcess,upTo_min,min_eq_left h]
  rfl

theorem LocallyAdmissible.drift_finite (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H)
    (t : ℝ≥0) : ∀ᵐ ω ∂P, Integrable (fun y => B.drift (upTo t H) (y,ω)) (base d) :=
  ((B.admissible_iff (hp.upTo t)).mp (ha t)).1

theorem LocallyAdmissible.marks (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ξ.LocalMarkCondition (scaleMark H B.K) := fun t => by
  rw [← scaleMark_upTo]
  exact ((B.admissible_iff (hp.upTo t)).mp (ha t)).2.1

theorem LocallyAdmissible.energy (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) :
    LocallyFiniteEnergy (B.σ * H) P := fun t => by
  rw [upTo_mul_right]
  exact ((B.admissible_iff (hp.upTo t)).mp (ha t)).2.2

theorem LocallyAdmissible.drift_continuous (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ∀ᵐ ω ∂P, Continuous (fun t => B.driftProcess H t ω) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => ha.drift_finite hp n] with ω h
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hc : Continuous (realPath (B.driftProcess (upTo n H)) ω) := by
    rw [B.drift_cumulative]
    exact cumulative_continuous measurable_fst (h n) (base_time_null d)
  apply (hc.comp NNReal.continuous_coe).continuousAt.congr
  filter_upwards [gt_mem_nhds hn] with s hs
  simp only [comp_apply,realPath,Real.toNNReal_coe,B.driftProcess_upTo H hs.le]

theorem LocallyAdmissible.drift_gridBV (ha : B.LocallyAdmissible H) (hp : ξ.Predictable H)
    (hT : 0 < T) : ∀ᵐ ω ∂P, GridBV T (realPath (B.driftProcess H) ω) := by
  filter_upwards [ha.drift_finite hp T.toNNReal] with ω hi
  have hu : GridBV T (realPath (B.driftProcess (upTo T.toNNReal H)) ω) := by
    rw [B.drift_cumulative]
    exact cumulative_gridBV measurable_fst hi hT
  obtain ⟨K,hK,h⟩ := hu
  refine ⟨K,hK,fun n => le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (h n)⟩
  intro i hi
  have hl := Finset.mem_range.mp hi
  have he j (hj : j ≤ n+1) := B.driftProcess_upTo H (Real.toNNReal_mono (itoNode_mem hT hj).2)
  simp only [delta,realPath,he _ hl.le,he _ (show i+1 ≤ n+1 from hl)]

end KernelModel
end LevyIntegration.Noise
