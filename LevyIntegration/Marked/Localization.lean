module

public import LevyIntegration.Marked.Variation

@[expose] public section

/-! # Removing all expectation bounds in the marked quadratic variation formula -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
variable {Z : ℝ≥0 → Ω → ℝ} {B : Ω → ℝ → ℝ}

theorem RealPredictable.markedJump_of_compensated (hr : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ξ.markMass cutSquare R ω ∂P) ≠ ∞)
    (hx : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t (Noise.clipped R)) (X t)) (t : ℝ≥0) :
    ξ.MarkedJump (Noise.markUpTo t R) ((ξ.largeProcess R + X) t) := by
  have hu := (ae_lt_top (hr.markMass cutSquare_meas) hf).mono fun _ h => h.ne
  refine ⟨hr.markUpTo t,hu.mono fun ω h => ne_top_of_le_ne_top h
    (ξ.markMass_upTo_le R cutSquare_zero ω t),?_⟩
  rw [clipped_upTo,Pi.add_apply,largeProcess,add_sub_cancel_left]
  exact (hx t).localCompensated (hr.clipped.markUpTo t)
    (markUpTo_second t (clipped_second ξ R hf))

/-- Agreement of the integral processes through a fixed endpoint on an
arbitrary measurable event. The event need not belong to the initial past. -/
theorem marked_agree_until (hx : ∀ t, ξ.MarkedJump (markUpTo t R) (X t))
    (hy : ∀ t, ξ.MarkedJump (markUpTo t S) (Y t))
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω))
    {E : Set Ω} (hm : MeasurableSet E) (b : ℝ≥0)
    (he : ∀ ω ∈ E, ∀ a, markTime a ∈ Ioc 0 (b:ℝ) → R ω a = S ω a) :
    ∀ᵐ ω ∂P.restrict E, ∀ t ≤ b, X t ω = Y t ω := by
  refine rightContinuous_agree_until ?_ (ae_restrict_of_ae hr) (ae_restrict_of_ae hs)
  intro t ht
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae ((hx t).agree (hy t))] with ω hω h
  apply h
  funext a
  by_cases ha : markTime a ∈ Ioc 0 (t:ℝ)
  · have hb := Ioc_subset_Ioc (le_refl (0:ℝ)) (NNReal.coe_le_coe.mpr ht) ha
    simp only [markUpTo,indicator_of_mem (mem_preimage.mpr ha),he ω hω a hb]
  simp only [markUpTo,indicator_of_notMem (mt mem_preimage.mp ha)]

theorem RealPredictable.marked_grid (hr : ξ.RealPredictable R)
    (hx : ∀ t, ξ.MarkedJump (Noise.markUpTo t R) (X t))
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hT : 0 < T)
    (hz : GridVariation P T (realPath Z) B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hm : ∀ t, AEMeasurable (Z t) P) (hb : ∀ t, AEMeasurable (fun ω => B ω t) P) :
    GridVariation P T (realPath (Z+X)) (B + ξ.markVariation R) := by
  let _ := ξ.isProbability
  let b := T.toNNReal
  let E := fun n : ℕ => {ω | ξ.markMass cutSquare (Noise.markUpTo b R) ω ≤ n}
  have he (n) : MeasurableSet (E n) :=
    measurableSet_le ((hr.markUpTo b).markMass cutSquare_meas) measurable_const
  have hcv : ∀ᵐ ω ∂P, ∃ n, ω ∈ E n := by
    filter_upwards [(hx b).finite] with ω h
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
    exact ⟨n,hn.le⟩
  apply gridVariation_of_cover he hcv hT
  intro n
  let S := ξ.markClip cutSquare R n
  have hp := hr.markClip cutSquare_meas cutSquare_zero n
  have hf := hr.markClip_finite cutSquare_meas cutSquare_zero n
  obtain ⟨Y,hy,ha,hd,_⟩ := hp.clipped.exists_marked_process (clipped_second ξ S hf)
  have hu := (ae_lt_top (hp.markMass cutSquare_meas) hf).mono fun _ h => h.ne
  have hl : ξ.LocalMarkCondition S := fun t => hu.mono fun ω h =>
    ne_top_of_le_ne_top h (ξ.markMass_upTo_le S cutSquare_zero ω t)
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => (ξ.largeProcess S + Y) t ω) := by
    filter_upwards [hp.large_paths hl,hd] with ω h h'
    exact fun t => (h.1.isRightContinuous t).add (h'.2.1.isRightContinuous t)
  have heq (ω) (hω : ω ∈ E n) (a) (hu : markTime a ∈ Ioc 0 (b:ℝ)) : R ω a = S ω a :=
    (hr.markClip_before cutSquare_meas cutSquare_zero (t := b) (n := n) hω a hu).symm
  have hag := marked_agree_until hx (hp.markedJump_of_compensated hf hy) hs hrc (he n) b heq
  refine ⟨_,_,hp.grid_with_compensated hf hy ha hT hz hc hm hb,?_⟩
  filter_upwards [hag,ae_restrict_mem (he n)] with ω h hω
  refine ⟨fun t ht => congrArg (realPath Z ω t + ·) (h _ (Real.toNNReal_mono ht.2)),?_⟩
  intro t ht
  apply congrArg (B ω t + ·)
  apply setIntegral_congr_fun (measurable_markTime measurableSet_Ioc)
  intro a ha
  have hle : t ≤ (b:ℝ) := ht.2.trans (Real.le_coe_toNNReal T)
  exact congrArg (· ^ 2) (heq ω hω a (Ioc_subset_Ioc (le_refl (0:ℝ)) hle ha))

end LevyIntegration.Noise
