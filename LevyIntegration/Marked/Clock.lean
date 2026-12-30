module

public import LevyIntegration.Process.CharacteristicClock
public import LevyIntegration.Process.MarkedLocal
public import LevyIntegration.Fubini.Difference

@[expose] public section

/-! # Predictable clocks for arbitrary real-valued mark fields -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

/-- Restriction by a predictable region of space-time. -/
def markOn (A : Set (ST d × Ω)) (R : MarkField d Ω) : MarkField d Ω :=
  fun ω => {a : Mark d | (a.1,ω) ∈ A}.indicator (R ω)

theorem RealPredictable.markOn (hr : ξ.RealPredictable R) (ha : ξ.PredictableRegion A) :
    ξ.RealPredictable (Noise.markOn A R) := by
  refine ⟨hr.measurable.indicator (ha.measurable.preimage
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)), ?_⟩
  exact hr.predictable.indicator (ha.predictable.preimage measurable_fst)

/-- Integrate the cost of a mark against the driver at a single space-time point. -/
def markDensity (ξ : Noise d P) (w : ℝ → ℝ≥0∞) (R : MarkField d Ω)
    (q : ST d × Ω) := ∫⁻ z, w (R q.2 (q.1,z)) ∂ξ.ν

def markMass (ξ : Noise d P) (w : ℝ → ℝ≥0∞) (R : MarkField d Ω)
    (ω : Ω) := ∫⁻ a, w (R ω a) ∂ξ.intensity

theorem RealPredictable.markDensity (hr : ξ.RealPredictable R) (hw : Measurable w) :
    Measurable (ξ.markDensity w R) := by
  let _ := ξ.sigmaFinite
  have h : Measurable (fun q : (ST d × Ω) × ℝ => w (R q.1.2 (q.1.1,q.2))) :=
    hw.comp (hr.measurable.comp (measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd)))
  exact h.lintegral_prod_right'

theorem RealPredictable.markMass (hr : ξ.RealPredictable R) (hw : Measurable w) :
    Measurable (ξ.markMass w R) :=
  (hw.comp hr.measurable).lintegral_prod_right'

theorem RealPredictable.mass_eq (hr : ξ.RealPredictable R) (hw : Measurable w) (ω : Ω) :
    ξ.markMass w R ω = ∫⁻ y, ξ.markDensity w R (y,ω) ∂base d := by
  let _ := ξ.sigmaFinite
  exact lintegral_prod _ (hw.comp (hr.path ω)).aemeasurable

theorem RealPredictable.past_markDensity (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (t : ℝ≥0) (ω : Ω) :
    past (ξ.markDensity w R) t ω = ξ.markMass w (Noise.markUpTo t R) ω := by
  rw [(hr.markUpTo t).mass_eq hw]
  unfold past window
  rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
  have ht : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), s ≠ (t:ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with y hy hp
  by_cases h : y.1 < (t:ℝ)
  · simp [Noise.markDensity,Noise.markUpTo,markTime,indicator,h,h.le,show 0 < y.1 from hp]
  simp [Noise.markDensity,Noise.markUpTo,markTime,indicator,h,hz,
    show ¬ y.1 ≤ (t:ℝ) from fun hl => h (hl.lt_of_ne hy)]

theorem RealPredictable.mark_clock (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (t : ℝ≥0) :
    Measurable[ξ.F t] (past (ξ.markDensity w R) t) := by
  rw [funext (hr.past_markDensity hw hz t)]
  have hm := hr.measurable_markUpTo t
  let : MeasurableSpace Ω := ξ.F t
  exact (hw.comp hm).lintegral_prod_right'

/-- Include the endpoint where the cumulative cost reaches the level. -/
def markRegion (ξ : Noise d P) (w : ℝ → ℝ≥0∞) (R : MarkField d Ω) (n : ℕ) :=
  {q : ST d × Ω | past (ξ.markDensity w R) q.1.1 q.2 ≤ n}

theorem RealPredictable.markRegion (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (n : ℕ) :
    ξ.PredictableRegion (ξ.markRegion w R n) := by
  let F := ξ.markDensity w R
  have hm : Measurable (fun q : ST d × Ω => past F q.1.1 q.2) := by
    rw [show (fun q : ST d × Ω => past F q.1.1 q.2) =
      (fun q => ⨆ r : ℚ, if (r:ℝ) < q.1.1 then past F r q.2 else 0)
      from funext fun _ => past_eq_iSup _ _ _]
    exact Measurable.iSup fun r => Measurable.ite (measurableSet_lt measurable_const
      measurable_fst.fst) ((measurable_past (hr.markDensity hw) r).comp measurable_snd)
      measurable_const
  refine ⟨measurableSet_le hm measurable_const,?_⟩
  have ht := budgetTime_stopping (hr.mark_clock hw hz) n
  have h := predictable_stochastic_interval ht
  simp_rw [le_budgetTime] at h
  exact h.preimage measurable_fst

def markClip (ξ : Noise d P) (w : ℝ → ℝ≥0∞) (R : MarkField d Ω) (n : ℕ) :=
  markOn (ξ.markRegion w R n) R

theorem RealPredictable.markClip (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (n : ℕ) :
    ξ.RealPredictable (ξ.markClip w R n) :=
  hr.markOn (hr.markRegion hw hz n)

theorem RealPredictable.markClip_eq (hr : ξ.RealPredictable R) (hw : Measurable w)
    (h : ξ.markMass w R ω ≤ n) : ξ.markClip w R n ω = R ω := by
  rw [hr.mass_eq hw] at h
  exact funext fun _ => indicator_of_mem
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans h) _

theorem RealPredictable.markClip_mass (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (n : ℕ) (ω : Ω) :
    ξ.markMass w (ξ.markClip w R n) ω =
      ∫⁻ y in {y | (y,ω) ∈ ξ.markRegion w R n}, ξ.markDensity w R (y,ω) ∂base d := by
  have hm : MeasurableSet {y | (y,ω) ∈ ξ.markRegion w R n} :=
    (hr.markRegion hw hz n).measurable.preimage (measurable_id.prodMk measurable_const)
  rw [(hr.markClip hw hz n).mass_eq hw, ← lintegral_indicator hm]
  refine lintegral_congr fun y => ?_
  by_cases h : (y,ω) ∈ ξ.markRegion w R n
  · simp [Noise.markDensity,Noise.markClip,Noise.markOn,h]
  · simp [Noise.markDensity,Noise.markClip,Noise.markOn,h,hz]

theorem RealPredictable.markClip_le (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (n : ℕ) (ω : Ω) :
    ξ.markMass w (ξ.markClip w R n) ω ≤ min (↑n) (ξ.markMass w R ω) := by
  rw [hr.markClip_mass hw hz,hr.mass_eq hw]
  exact le_min (GaussianWhite.mass_through_le _ _ _)
    (lintegral_mono' Measure.restrict_le_self le_rfl)

theorem RealPredictable.markClip_finite (hr : ξ.RealPredictable R)
    (hw : Measurable w) (hz : w 0 = 0) (n : ℕ) :
    (∫⁻ ω, ξ.markMass w (ξ.markClip w R n) ω ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  exact ne_top_of_le_ne_top (by simp : (∫⁻ _ : Ω, (↑n:ℝ≥0∞) ∂P) ≠ ∞)
    (lintegral_mono fun ω => (hr.markClip_le hw hz n ω).trans (min_le_left _ _))

end LevyIntegration.Noise
