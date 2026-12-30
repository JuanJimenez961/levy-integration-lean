module

public import LevyIntegration.Process.CharacteristicClock
public import LevyIntegration.Process.MarkedLocal

@[expose] public section

/-! # Canonical components of the jump integral

We use the truncation of the transformed mark, including jumps of size
exactly one in the compensated term. All three processes are defined
using the same representatives as the integral.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open ProbabilityTheory

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ}

def driftPart (ξ : Noise d P) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ y, ξ.drift (upTo t H (y,ω)) ∂base d

def largePart (ξ : Noise d P) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ a, above 0 (jump (upTo t H) ω a) ∂ξ.N ω

def smallMark (H : Field d Ω) : MarkField d Ω :=
  fun ω a => χ (jump H ω a)

def smallPart (ξ : Noise d P) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω - ξ.largeDrift (upTo t H) ω

theorem canonical_sum (ξ : Noise d P) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :
    X = ξ.driftPart H + ξ.largePart H + ξ.smallPart H X := by
  funext t ω
  simp only [driftPart,largePart,smallPart,largeDrift,Pi.add_apply]
  ring

theorem Predictable.smallMark (hp : ξ.Predictable H) : ξ.RealPredictable (Noise.smallMark H) :=
  hp.jump.realtest measurable_χ

omit m in
theorem transform_upTo (H : Field d Ω) (t : ℝ≥0) (f : ℝ → ℝ) (hz : f 0 = 0) (ω : Ω) :
    (fun a => f (jump (upTo t H) ω a)) =
      (markTime ⁻¹' Ioc 0 (t:ℝ)).indicator (fun a => f (jump H ω a)) := by
  funext a
  simp only [jump,upTo,indicator,mem_ofPred_eq,mem_preimage,mem_Ioc,markTime]
  split <;> simp [hz]

omit m in
theorem smallMark_upTo (H : Field d Ω) (t : ℝ≥0) :
    smallMark (upTo t H) = markUpTo t (smallMark H) :=
  funext (transform_upTo H t χ (by simp [χ]))

theorem largePart_eq (ξ : Noise d P) (H : Field d Ω) (ω : Ω) (t : ℝ≥0) :
    ξ.largePart H t ω = rawPath (ξ.N ω) (retain (jump H) 0 ω) t := by
  rw [largePart,transform_upTo H t (above 0) (by simp [above]),
    integral_indicator (measurable_markTime measurableSet_Ioc)]
  rfl

theorem smallPart_stopped (ξ : Noise d P) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    ξ.smallPart (stopAt τ H) (stoppedProcess X τ) = stoppedProcess (ξ.smallPart H X) τ := by
  funext t ω
  simp only [stoppedProcess,smallPart,largeDrift,jump,upTo_stopAt]

private theorem small_eq {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n) :
    ξ.small H (n+1) = smallMark H := by
  have he : ξ.stop H (n+1) = H := by
    funext z
    exact (stopped_eq_of_mass_lt (ξ := ξ) (H := H) (ω := z.2) (n := n+1)
      ((hb z.2).trans_lt (Nat.cast_lt.mpr n.lt_succ_self)) z.1).symm
  exact congrArg smallMark he

theorem smallMark_second (hp : ξ.Predictable H) {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n) :
    (∫⁻ ω, ∫⁻ a, ‖smallMark H ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  rw [← small_eq hb]
  exact small_finite hp (ae_of_all _ fun ω => ne_top_of_le_ne_top (by simp) (hb ω)) _

theorem IsIntegralProcess.compensated_small (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n) (t : ℝ≥0) :
    ξ.CompensatedL2 (markUpTo t (smallMark H)) (ξ.smallPart H X t) := by
  have hu (ω) := (ξ.mass_upTo_le H ω t).trans (hb ω)
  obtain ⟨Z,hz,he⟩ := ((integral_iff_canonical (hp.upTo t)).mp (hx t)).2 (n+1)
  have hl : ∀ᵐ ω ∂P, ω ∈ ξ.levelEvent (upTo t H) (n+1) :=
    ae_of_all _ fun ω => (hu ω).trans_lt (Nat.cast_lt.mpr n.lt_succ_self)
  rw [Measure.restrict_eq_self_of_ae_mem hl] at he
  rw [small_eq hu,smallMark_upTo] at hz
  apply hz.congr_right
  filter_upwards [he] with ω hω
  simp only [smallPart,hω,Pi.add_apply,add_sub_cancel_left]

theorem IsIntegralProcess.small_martingale (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) {n : ℕ} (hb : ∀ ω, ξ.mass H ω ≤ n) :
    Martingale (ξ.smallPart H X) ξ.F P := by
  let _ := ξ.complete
  have h2 := smallMark_second hp hb
  have hu := hx.compensated_small hp hb
  obtain ⟨U,hU,ha,_⟩ := hp.smallMark.exists_marked_process h2
  refine hp.smallMark.marked_martingale h2 hu ?_
  intro t A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (ha t hA) (μ := P)
  exact EventuallyEq.preimage ((hu t).ae_eq (hU t) (hp.smallMark.markUpTo t)
    (markUpTo_second t h2)) A

theorem IsIntegralProcess.small_zero (hx : ξ.IsIntegralProcess H X) :
    ξ.smallPart H X 0 =ᵐ[P] 0 := by
  let _ := ξ.isProbability
  have he : upTo 0 H = 0 := by
    funext z
    simp [upTo,indicator,show ∀ x : ℝ, ¬ (0 < x ∧ x ≤ 0) from
      fun _ h => not_lt_of_ge h.2 h.1]
  have hi := hx 0
  rw [he] at hi
  have hh := tendstoInMeasure_ae_unique hi.2 ξ.isIntegral_zero.2
  filter_upwards [hh] with ω hω
  simp [smallPart,he,hω,largeDrift,drift,jump,χ,above]

/-- True local martingale in the sense of the filtration's localizing
sequences. No expected mass bound on the original field is needed. -/
theorem IsIntegralProcess.small_local_martingale (hx : ξ.IsIntegralProcess H X)
    (hp : ξ.Predictable H) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Locally (fun M => Martingale M ξ.F P) ξ.F (ξ.smallPart H X) P := by
  let _ := ξ.complete
  refine ⟨_,hx.locally.characteristicTime hp,fun n => ?_⟩
  have ht := hp.characteristicTime n
  have hm := (hx.stopped hp ht hr).small_martingale (hp.stopAt ht) (fun ω => ξ.mass_stopAt_le H ω n)
  rw [smallPart_stopped] at hm
  let τ := ξ.characteristicTime H n
  have he (t : ℝ≥0) : stoppedProcess (ξ.smallPart H X) τ t =ᵐ[P]
      stoppedProcess (fun i => {ω | ⊥ < τ ω}.indicator (ξ.smallPart H X i)) τ t := by
    filter_upwards [hx.small_zero] with ω hω
    by_cases h : ⊥ < τ ω
    · simp only [stoppedProcess,indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h)]
    · have hz := not_bot_lt_iff.mp h
      simp only [stoppedProcess,indicator_of_notMem
        (show ω ∉ {ω | ⊥ < τ ω} from h),hz,min_eq_right bot_le]
      exact hω
  refine ⟨?_,fun s t hst => ?_⟩
  · intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    exact Filtration.IsComplete.measurableSet_of_ae_eq
      ((hm.stronglyAdapted t).measurable hA) (μ := P) (EventuallyEq.preimage (he t).symm A)
  · exact (condExp_congr_ae (he t).symm).trans ((hm.condExp_ae_eq hst).trans (he s))

end LevyIntegration.Noise
