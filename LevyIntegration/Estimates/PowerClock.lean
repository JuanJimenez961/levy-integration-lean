module

public import LevyIntegration.Estimates.Power
public import LevyIntegration.Estimates.Comparison
public import LevyIntegration.Process.Cadlag
public import LevyIntegration.Algebra.Linear

@[expose] public section

/-! # Power clocks and localization without a second moment -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open ProbabilityTheory MaximalInequality

omit m in
theorem past_power (hq : 0 < q) (H : Field d Ω) (t : ℝ≥0) (ω : Ω) :
    past (powerDensity q H) t ω = pathPower q (upTo t H) ω := by
  unfold past window pathPower powerDensity
  rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
  have ht : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), s ≠ (t:ℝ) := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with y hy hp
  by_cases h : y.1 < (t:ℝ)
  · simp [upTo,indicator,h,h.le,show 0 < y.1 from hp]
  simp [upTo,indicator,h,show ¬ y.1 ≤ (t:ℝ) from fun hl => h (hl.lt_of_ne hy),
    ENNReal.zero_rpow_of_pos hq]

theorem Predictable.power_clock (hp : ξ.Predictable H) (hq : 0 < q) (t : ℝ≥0) :
    Measurable[ξ.F t] (past (powerDensity q H) t) := by
  rw [show past (powerDensity q H) t = _ from funext (past_power hq H t)]
  have hm := hp.measurable_upTo t
  let : MeasurableSpace Ω := ξ.F t
  exact (hm.eNorm.pow_const q).lintegral_prod_left'

omit m in
theorem power_stopped (hq : 0 < q) (H : Field d Ω) (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathPower q (upTo t (stopAt τ H)) ω = past (powerDensity q H) (capTime t (τ ω)) ω := by
  rw [past_power hq]
  simp only [pathPower,powerDensity,upTo_stopAt,capTime]

theorem MomentAssumptions.locally (h : ξ.MomentAssumptions q) (hp : ξ.Predictable H)
    (he : ∀ t, ∀ᵐ ω ∂P, pathPower q (upTo t H) ω ≠ ∞) : ξ.LocallyAdmissible H :=
  fun t => h.admissible (hp.upTo t) (he t)

theorem MomentAssumptions.stoppedMoment (h : ξ.MomentAssumptions q) :
    ∃ C : ℝ≥0, ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, ξ.Predictable H →
      ξ.IsIntegralProcess H X → (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, ξ.StoppedMoment X t q (powerDensity q H) (C * ξ.momentRate q) := by
  obtain ⟨C,hC⟩ := h.estimate
  refine ⟨C,?_⟩
  intro H X hp hx hr t
  refine ⟨hx.adapted hp,hp.power_clock h.pos,fun τ hτ _ => ?_⟩
  have hu := (hp.stopAt hτ).upTo t
  have hi := hx.stopped hp hτ hr t
  refine ⟨IsIntegral.aemeasurable hi hu,?_⟩
  simp_rw [← power_stopped h.pos]
  exact hC hu hi

theorem MomentAssumptions.maximal_fractional (h : ξ.MomentAssumptions q)
    (hp : 0 < p) (hpq : p < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, ξ.Predictable H →
      ξ.IsIntegralProcess H X → (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤
        C * ∫⁻ ω, pathPower q (upTo t H) ω ^ (p/q) ∂P := by
  obtain ⟨C,hC⟩ := h.stoppedMoment
  refine ⟨1 + C * ξ.momentRate q * ENNReal.ofReal (1/(1-p/q)),?_,?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h.finite) ENNReal.ofReal_ne_top⟩
  intro H X hu hx hr t
  simpa only [past_power h.pos] using (hC hu hx hr t).maximal hr hp hpq

end LevyIntegration.Noise
