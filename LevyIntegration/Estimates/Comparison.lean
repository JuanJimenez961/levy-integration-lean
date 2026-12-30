module

public import LevyIntegration.Estimates.Layer
public import LevyIntegration.Estimates.Crossing
public import LevyIntegration.Process.Clock
public import LevyIntegration.Process.Approximation

@[expose] public section

/-! # Maximal moments from stopped values and a space-time clock -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

open MaximalInequality
variable {F : ST d × Ω → ℝ≥0∞} {K : ℝ≥0∞} {p q : ℝ} {t : ℝ≥0}

/-- Control at stops on which the clock is bounded. There is no assumption
about the expected clock on the original horizon. -/
structure StoppedMoment (ξ : Noise d P) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (q : ℝ)
    (F : ST d × Ω → ℝ≥0∞) (K : ℝ≥0∞) : Prop where
  adapted : Adapted ξ.F X
  clock : ∀ r : ℝ≥0, Measurable[ξ.F r] (past F r)
  estimate : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ξ.F τ →
    (∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ ω, past F (capTime t (τ ω)) ω ≤ c) →
    AEMeasurable (stoppedProcess X τ t) P ∧
    (∫⁻ ω, ‖stoppedProcess X τ t ω‖ₑ ^ q ∂P) ≤
      K * ∫⁻ ω, past F (capTime t (τ ω)) ω ∂P

theorem StoppedMoment.finite_tail (h : ξ.StoppedMoment X t q F K)
    {S : Finset ℝ≥0} (hs : ∀ r ∈ S, r ≤ t) (hne : S.Nonempty) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    c * P {ω | c ≤ ENNReal.ofReal (peak X S ω) ^ q ∧ past F t ω ≤ c} ≤
      K * ∫⁻ ω, min c (past F t ω) ∂P := by
  obtain ⟨τ,hτ,hcross⟩ := peak_stop h.adapted hs hne q c
  let σ := fun ω => min (τ ω) (budgetStop F c ω)
  have hσ : IsStoppingTime ξ.F σ := hτ.min (budgetStop_stopping h.clock c)
  have hle (ω) : past F (capTime t (σ ω)) ω ≤ c := by
    apply (le_budgetStop F c ω _).mp
    rw [capTime_coe]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hm,hb⟩ := h.estimate σ hσ ⟨c,hc,hle⟩
  have hsub : {ω | c ≤ ENNReal.ofReal (peak X S ω) ^ q ∧ past F t ω ≤ c} ⊆
      {ω | c ≤ ‖stoppedProcess X σ t ω‖ₑ ^ q} := by
    rintro ω ⟨hw,hω⟩
    have ht := (le_budgetStop F c ω t).mpr hω
    have he : min (↑t : WithTop ℝ≥0) (σ ω) = min ↑t (τ ω) := by
      rw [show σ ω = _ from rfl,← min_assoc,min_eq_left ((min_le_left _ _).trans ht)]
    change c ≤ ‖stoppedProcess X σ t ω‖ₑ ^ q
    simpa only [stoppedProcess,he] using hcross ω hw
  exact (mul_le_mul' le_rfl (measure_mono hsub)).trans
    ((mul_meas_ge_le_lintegral₀ (hm.eNorm.pow_const q) c).trans
      (hb.trans (mul_le_mul' le_rfl (lintegral_mono fun ω => le_min (hle ω)
        (past_mono_time F ω (NNReal.coe_le_coe.mpr (capTime_le t (σ ω))))))))

/-- A Lenglart-type estimate for all strictly smaller positive exponents. -/
theorem StoppedMoment.maximal (h : ξ.StoppedMoment X t q F K)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) (hp : 0 < p) (hpq : p < q) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤ (1 + K * ENNReal.ofReal (1/(1-p/q))) *
      ∫⁻ ω, past F t ω ^ (p/q) ∂P := by
  have := ξ.isProbability
  have hq := hp.trans hpq
  rw [runningSup_moment hp h.adapted hr]
  apply iSup_le
  intro n
  have hu := ((peak_measurable h.adapted (sampleTimes_le t n)).mono
    (ξ.F.le t) le_rfl).ennreal_ofReal
  have ha := (h.clock t).mono (ξ.F.le t) le_rfl
  have h' := fractional_bound (div_pos hp hq) ((div_lt_one hq).mpr hpq)
    (hu.pow_const q).aemeasurable ha
    (fun _ _ hc => h.finite_tail (sampleTimes_le t n) ⟨t,Finset.mem_insert_self _ _⟩ hc)
  simpa only [← ENNReal.rpow_mul,mul_div_cancel₀ _ hq.ne'] using h'

end LevyIntegration.Noise
