module

public import LevyIntegration.Characteristics.Variation

@[expose] public section

/-! # Local compensation of the small jumps with the canonical truncation -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem IsIntegralProcess.small_local_marked (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.IsLocalMarkedIntegral (smallMark H) (ξ.smallPart H X) := by
  let τ := ξ.characteristicTime H
  let G (n : ℕ) := stopAt (τ n) H
  let Y (n : ℕ) := stoppedProcess X (τ n)
  have ht (n) := hp.characteristicTime n
  have hg (n) : ξ.Predictable (G n) := hp.stopAt (ht n)
  have hu (n) : ξ.IsIntegralProcess (G n) (Y n) := hx.stopped hp (ht n) hr
  have hy (n) : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y n t ω) :=
    hr.mono fun _ h => rightContinuous_capTime h _
  have hb (n) (ω) : ξ.mass (G n) ω ≤ n := ξ.mass_stopAt_le H ω n
  refine IsLocalMarkedIntegral.of_eventually hp.smallMark
    (fun n => (hg n).smallMark) (fun n => smallMark_second (hg n) (hb n))
    (fun n => (hu n).compensated_small (hg n) (hb n))
    (fun n t => (((hu n).small_martingale (hg n) (hb n)).stronglyAdapted t).measurable) ?_ ?_
  · intro n
    filter_upwards [(hu n).cadlag (hg n) (hy n),
      drift_continuous (hg n) (ξ.admissible_stopped H n),
      large_cadlag (hg n) (ξ.admissible_stopped H n)] with ω hω hd hl
    exact hω.sub (hd.isCadlag.add hl)
  filter_upwards [hx.locally.eventually_before] with ω hω
  intro b
  filter_upwards [hω b] with n hn
  constructor
  · intro a ha
    have hm : 0 < a.1.1 ∧ (a.1.1.toNNReal : WithTop ℝ≥0) ≤ τ n ω :=
      ⟨ha.1,(WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ha.2)).trans hn⟩
    simp only [G,smallMark,jump,stopAt,indicator,mem_ofPred_eq,ite_eq_left hm]
  · intro t ht'
    unfold G Y
    rw [smallPart_stopped]
    exact stopped_eq_on ((WithTop.coe_le_coe.mpr ht').trans hn) _

theorem driftPart_adapted (hp : ξ.Predictable H) : Adapted ξ.F (ξ.driftPart H) := by
  intro t
  have hm := ξ.measurable_drift.comp (hp.measurable_upTo t)
  let : MeasurableSpace Ω := ξ.F t
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem IsIntegralProcess.large_adapted (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) : Adapted ξ.F (ξ.largePart H) := by
  have he : ξ.largePart H = X - (ξ.driftPart H + ξ.smallPart H X) := by
    funext t ω
    simp only [largePart,driftPart,Pi.sub_apply,Pi.add_apply,smallPart,largeDrift]
    ring
  rw [he]
  exact fun t => (hx.adapted hp t).sub
    ((driftPart_adapted hp t).add ((hx.small_local_marked hp hr).2.1 t))

theorem IsIntegralProcess.large_cadlag (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => ξ.largePart H t ω) := by
  filter_upwards [hx.cadlag hp hr,hx.locally.drift_continuous hp,
    (hx.small_local_marked hp hr).2.2.1] with ω hx' hd hs
  have he : (fun t => ξ.largePart H t ω) = (fun t => X t ω) -
      ((fun t => ξ.driftPart H t ω) + (fun t => ξ.smallPart H X t ω)) := by
    funext t
    simp only [largePart,driftPart,Pi.sub_apply,Pi.add_apply,smallPart,largeDrift]
    ring
  rw [he]
  exact hx'.sub (hd.isCadlag.add hs)

end LevyIntegration.Noise
