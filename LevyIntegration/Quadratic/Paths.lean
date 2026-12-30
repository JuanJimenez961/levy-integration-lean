module

public import LevyIntegration.Quadratic.Mixed
public import LevyIntegration.Ito.Square

@[expose] public section

/-! # Identifying jumps simultaneously at all times -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem drift_continuous (hp : ξ.Predictable H) (ha : ξ.admissible H) :
    ∀ᵐ ω ∂P, Continuous (fun t => ξ.driftPart H t ω) := by
  filter_upwards [hp.finite ha] with ω hω
  have hc : Continuous (realPath (ξ.driftPart H) ω) := by
    rw [driftPart_eq]
    exact cumulative_continuous measurable_fst hω.1 (base_time_null d)
  simpa only [realPath,comp_def,Real.toNNReal_coe] using hc.comp NNReal.continuous_coe

theorem large_cadlag (hp : ξ.Predictable H) (ha : ξ.admissible H) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => ξ.largePart H t ω) := by
  filter_upwards [hp.finite ha] with ω hω
  simp only [largePart_eq]
  exact rawPath_cadlag (hω.2 0).1

theorem smallPart_right
    (hp : ξ.Predictable H) (ha : ξ.admissible H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun t => ξ.smallPart H X t ω) := by
  filter_upwards [hr,drift_continuous hp ha,large_cadlag hp ha] with ω hω hd hl
  exact fun t => (hω t).sub (hd.continuousWithinAt.add (hl.isRightContinuous t))

private theorem bounded_jumps (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t)) := by
  have ha : ξ.admissible H := ae_of_all _ fun ω => ne_top_of_le_ne_top (by simp) (hb ω)
  obtain ⟨_,_,hm⟩ := hp.smallMark.marked_approximation (smallMark_second hp hb)
    (hx.compensated_small hp hb) (smallPart_right hp ha hr)
  filter_upwards [hm,drift_continuous hp ha,hp.finite ha,ξ.ae_simpleSample] with ω hω hd hf hs
  intro t
  have hl : Tendsto (fun s => ξ.largePart H s ω) (𝓝[<] t)
      (𝓝 (ξ.largePart H t ω - above 0 (sliceValue (ξ.N ω) (jump H ω) t))) := by
    simp only [largePart_eq]
    rw [← hs.slice_transform (jump H ω) (above 0) (by simp [above])]
    exact (rawPath_limits (hf.2 0).1 t).2
  have hu := hω.2.2.1 t
  have hv : sliceValue (ξ.N ω) (smallMark H ω) t = χ (sliceValue (ξ.N ω) (jump H ω) t) :=
    hs.slice_transform (jump H ω) χ (by simp [χ]) _
  rw [hv] at hu
  have he (x : ℝ) : above 0 x + χ x = x := by
    by_cases h : |x| ≤ 1
    · simp [above,χ,h,not_lt.mpr h]
    · simp [above,χ,h,lt_of_not_ge h]
  have hk := ((hd.continuousWithinAt (s := Iio t) (x := t)).tendsto.add hl).add hu
  have hsum (s) : ξ.driftPart H s ω + ξ.largePart H s ω + ξ.smallPart H X s ω = X s ω :=
    congrFun (congrFun (ξ.canonical_sum H X).symm s) ω
  have hid (u : ℝ) : ξ.driftPart H t ω + (ξ.largePart H t ω - above 0 u) +
      (ξ.smallPart H X t ω - χ u) = X t ω - u := by
    linear_combination hsum t - he u
  simpa only [hid,hsum] using hk

omit m in
theorem stopped_eq_on {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : ↑t ≤ τ ω) (X : ℝ≥0 → Ω → ℝ) : stoppedProcess X τ t ω = X t ω := by
  have he : capTime t (τ ω) = t := by
    apply WithTop.coe_eq_coe.mp
    rw [capTime_coe,min_eq_left h]
  exact congrArg (fun u => X u ω) he

theorem LocallyAdmissible.eventually_before (ha : ξ.LocallyAdmissible H) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, ↑t ≤ ξ.characteristicTime H n ω := by
  filter_upwards [ae_all_iff.mpr fun j : ℕ => ha j] with ω hω
  intro t
  obtain ⟨j,hj⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hω j)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact le_trans (WithTop.coe_le_coe.mpr hj.le)
    ((ξ.le_characteristicTime H i ω j).mpr (hn.le.trans (Nat.cast_le.mpr hi)))

theorem IsIntegralProcess.jumps (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t)) := by
  have ht := hp.characteristicTime
  have he (n) := bounded_jumps (hx.stopped hp (ht n) hr) (hp.stopAt (ht n))
    (fun ω => ξ.mass_stopAt_le H ω n) (hr.mono fun _ h => rightContinuous_capTime h _)
  filter_upwards [hx.locally.eventually_before,ae_all_iff.mpr he] with ω hu hv
  intro t ht'
  obtain ⟨n,hn⟩ := (hu t).exists
  let τ := ξ.characteristicTime H n
  have hs : sliceValue (ξ.N ω) (jump (stopAt τ H) ω) t =
      sliceValue (ξ.N ω) (jump H ω) t := by
    apply setIntegral_congr_ae (measurable_markTime (measurableSet_singleton _))
    refine ae_of_all _ fun a ha => ?_
    have ha' : a.1.1 = (t:ℝ) := ha
    have hm : 0 < a.1.1 ∧ (a.1.1.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
      rw [ha',Real.toNNReal_coe]
      exact ⟨ht',hn⟩
    simp only [jump,stopAt,indicator,mem_ofPred_eq,hm.1,hm.2,and_self,ite_true]
  have h := hv n t
  rw [stopped_eq_on hn,hs] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact stopped_eq_on ((WithTop.coe_le_coe.mpr (show s < t from hs').le).trans hn) _

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem IsProcess.jumps (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => X s ω) (𝓝[<] t)
      (𝓝 (X t ω - sliceValue (ξ.N ω) (jump H ω) t)) := by
  obtain ⟨J,Z,hj,_,hc,rfl⟩ := hx.components
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => J t ω) := by
    filter_upwards [hr] with ω hω
    intro t
    have he : (fun s => (J + Z) s ω) - (fun s => Z s ω) = fun s => J s ω := by
      funext s
      simp
    rw [← he]
    exact (hω t).sub (hc ω).continuousWithinAt
  filter_upwards [hj.jumps hx.predictable hrc] with ω hω
  intro t ht
  rw [Pi.add_apply,Pi.add_apply,add_sub_right_comm]
  exact (hω t ht).add (hc ω).continuousWithinAt.tendsto

end MixedBasis
end LevyIntegration.Noise
