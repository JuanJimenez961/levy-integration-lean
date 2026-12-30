module

public import LevyIntegration.Quadratic.Poisson
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

/-! # Finite variation of the canonical drift and large jump sum -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem cumulative_variation {α : Type*} [MeasurableSpace α] {μ : Measure α} {u g : α → ℝ}
    (hu : Measurable u) (hg : Integrable g μ) (T : ℝ≥0) :
    eVariationOn (fun t : ℝ≥0 => cumulative u μ g t) (Icc 0 T) ≤
      ENNReal.ofReal (∫ x, ‖g x‖ ∂μ) := by
  let V (t : ℝ≥0) := timePrimitive u μ (fun x => ‖g x‖) t
  have hm : Monotone V := fun _ _ h => setIntegral_mono_set hg.norm.integrableOn
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hx => le_trans hx h)
  apply iSup_le
  rintro ⟨n,⟨x,hx,_⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (V (x (i+1)) - V (x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (x i:ℝ) ≤ (x (i+1):ℝ) := hx (Nat.le_succ _)
      simp only [edist_dist,dist_eq_norm,cumulative,V]
      rw [
        ← timePrimitive_sub hu hg (x (i+1)).coe_nonneg,
        ← timePrimitive_sub hu hg (x i).coe_nonneg,sub_sub_sub_cancel_right,
        timePrimitive_sub hu hg hi,timePrimitive_sub hu hg.norm hi]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ENNReal.ofReal (V (x n) - V (x 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hm (hx (Nat.le_succ i)))),
        Finset.sum_range_sub (fun i => V (x i))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact (sub_le_self _ (integral_nonneg fun _ => norm_nonneg _)).trans
        (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) hg.norm)

theorem finite_variation (hp : ξ.Predictable H) (ha : ξ.admissible H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      BoundedVariationOn (fun t => ξ.driftPart H t ω) (Icc 0 T) ∧
      BoundedVariationOn (fun t => ξ.largePart H t ω) (Icc 0 T) := by
  filter_upwards [hp.finite ha] with ω hi
  have he : (fun t : ℝ≥0 => ξ.driftPart H t ω) =
      (fun t : ℝ≥0 => cumulative Prod.fst (base d) (fun y => ξ.drift (H (y,ω))) t) := by
    funext t
    simpa only [realPath,Real.toNNReal_coe] using congrFun (ξ.driftPart_eq H ω) (t:ℝ)
  intro T
  rw [he]
  refine ⟨(cumulative_variation measurable_fst hi.1 T).trans_lt ENNReal.ofReal_lt_top |>.ne,?_⟩
  simp only [largePart_eq]
  exact ((cumulative_variation measurable_markTime (hi.2 0).1 T).trans_lt ENNReal.ofReal_lt_top).ne

theorem driftPart_stopped (ξ : Noise d P) (H : Field d Ω) (τ : Ω → WithTop ℝ≥0) :
    ξ.driftPart (stopAt τ H) = stoppedProcess (ξ.driftPart H) τ := by
  funext t ω
  simp only [driftPart,stoppedProcess,upTo_stopAt]

theorem largePart_stopped (ξ : Noise d P) (H : Field d Ω) (τ : Ω → WithTop ℝ≥0) :
    ξ.largePart (stopAt τ H) = stoppedProcess (ξ.largePart H) τ := by
  funext t ω
  simp only [largePart,stoppedProcess,jump,upTo_stopAt]

theorem LocallyAdmissible.finite_variation (ha : ξ.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      BoundedVariationOn (fun t => ξ.driftPart H t ω) (Icc 0 T) ∧
      BoundedVariationOn (fun t => ξ.largePart H t ω) (Icc 0 T) := by
  have h (n) := Noise.finite_variation (hp.stopAt (hp.characteristicTime n)) (ξ.admissible_stopped H n)
  filter_upwards [ha.eventually_before,ae_all_iff.mpr h] with ω hu hv
  intro T
  obtain ⟨n,hn⟩ := (hu T).exists
  have he (Z : ℝ≥0 → Ω → ℝ) :
      eVariationOn (fun t => Z t ω) (Icc 0 T) =
      eVariationOn (fun t => stoppedProcess Z (ξ.characteristicTime H n) t ω) (Icc 0 T) :=
    eVariationOn.congr fun _ ht => (stopped_eq_on ((WithTop.coe_le_coe.mpr ht.2).trans hn) Z).symm
  have hb := hv n T
  rw [driftPart_stopped,largePart_stopped] at hb
  unfold BoundedVariationOn
  rw [he,he (ξ.largePart H)]
  exact hb

theorem LocallyAdmissible.drift_continuous (ha : ξ.LocallyAdmissible H) (hp : ξ.Predictable H) :
    ∀ᵐ ω ∂P, Continuous (fun t => ξ.driftPart H t ω) := by
  have h (n) := Noise.drift_continuous (hp.stopAt (hp.characteristicTime n)) (ξ.admissible_stopped H n)
  filter_upwards [ha.eventually_before,ae_all_iff.mpr h] with ω hu hv
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n,hn⟩ := (hu (t+1)).exists
  have hc := hv n
  rw [driftPart_stopped] at hc
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (lt_add_one t)] with s hs
  exact (stopped_eq_on ((WithTop.coe_le_coe.mpr (show s < t+1 from hs).le).trans hn) _).symm

end LevyIntegration.Noise
