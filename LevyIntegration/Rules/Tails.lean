module

public import LevyIntegration.Rules.Scaling

@[expose] public section

/-! # Uniform tail probabilities and the small-scalar limit -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

private theorem cap_split [IsProbabilityMeasure P] {Z : Ω → ℝ≥0∞}
    (hz : AEMeasurable Z P) (a b : ℝ≥0∞) :
    (∫⁻ ω, min 1 (a * Z ω) ∂P) ≤ a * b + P {ω | b < Z ω} := by
  let A := {ω | b < Z ω}
  have hm : NullMeasurableSet A P := nullMeasurableSet_lt aemeasurable_const hz
  calc
    _ ≤ ∫⁻ ω, a * b + A.indicator 1 ω ∂P := by
      refine lintegral_mono fun ω => ?_
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact (min_le_left _ _).trans le_add_self
      exact (min_le_right _ _).trans
        ((mul_le_mul_right (le_of_not_gt h) _).trans le_self_add)
    _ = _ := by rw [lintegral_add_left measurable_const,lintegral_const,
      measure_univ,mul_one,lintegral_indicator_one₀ hm]

/-- A family of nonnegative random variables is uniformly bounded in
probability exactly when its capped expectations vanish uniformly after
scaling down. It suffices to know the least upper bounds of those
expectations. -/
theorem tail_criterion [IsProbabilityMeasure P] {w M : ℝ → ℝ≥0∞}
    {U : (Ω → ℝ≥0∞) → Prop} (hm : ∀ Z, U Z → AEMeasurable Z P)
    (hw : Tendsto w (𝓝 0) (𝓝 0)) (hp : ∀ r : ℝ, 0 < r → w r ≠ 0)
    (hf : ∀ r, w r ≠ ∞)
    (he : ∀ r b, M r ≤ b ↔ ∀ Z, U Z → (∫⁻ ω, min 1 (w r * Z ω) ∂P) ≤ b) :
    Tendsto M (𝓝 0) (𝓝 0) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ Z, U Z → P {ω | b < Z ω} ≤ ε := by
  constructor
  · intro ht ε hε
    obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin.and
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht).eventually_le_const hε))).exists
    have h0 := hp r hr
    refine ⟨(w r)⁻¹,ENNReal.inv_ne_top.mpr h0,fun Z hz => ?_⟩
    have hm' := meas_ge_le_lintegral_div
      (aemeasurable_const.min (aemeasurable_const.mul (hm Z hz)) :
        AEMeasurable (fun ω => min 1 (w r * Z ω)) P) one_ne_zero ENNReal.one_ne_top
    rw [div_one] at hm'
    refine (measure_mono ?_).trans (hm'.trans ((he r ε).mp h Z hz))
    intro ω hω
    exact le_min le_rfl ((ENNReal.inv_le_iff_le_mul (fun _ => h0)
      (fun h => False.elim (hf r h))).mp (le_of_lt hω))
  intro ht
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hpos := ENNReal.half_pos hε.ne'
  obtain ⟨b,hb,hu⟩ := ht _ hpos
  have h := ENNReal.Tendsto.mul_const hw (.inr hb)
  rw [zero_mul] at h
  filter_upwards [h.eventually_le_const hpos] with r hr
  exact (he r ε).mpr fun Z hz =>
    (cap_split (hm Z hz) _ b).trans ((add_le_add hr (hu Z hz)).trans_eq (ENNReal.add_halves ε))

/-- Integrability is equivalent to boundedness in probability of
the simple integrals dominated by H. The bound is uniform over tests. -/
theorem OrderContinuousOnSimple.bounded_iff (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) :
    D.DaniellIntegrable H ↔
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℝ≥0∞, b ≠ ∞ ∧
      ∀ S, ξ.SimpleField S → (∀ q, |S q| ≤ |H q|) →
        ∀ I, D.value S I → P {ω | b < ‖I ω‖ₑ} ≤ ε := by
  let _ := ξ.isProbability
  let U := fun Z : Ω → ℝ≥0∞ => ∃ S I, ξ.SimpleField S ∧ (∀ q, |S q| ≤ |H q|) ∧
    D.value S I ∧ Z = (fun ω => ‖I ω‖ₑ)
  have hm : ∀ Z, U Z → AEMeasurable Z P := by
    rintro _ ⟨_,_,hs,_,hi,rfl⟩
    exact (D.measurable hs hi).eNorm
  have hw : Tendsto (fun r : ℝ => ‖r‖ₑ) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).eNorm
  have he (r : ℝ) (b : ℝ≥0∞) : D.mean (r • H) ≤ b ↔
      ∀ Z, U Z → (∫⁻ ω, min 1 (‖r‖ₑ * Z ω) ∂P) ≤ b := by
    constructor
    · rintro h _ ⟨S,I,hs,hb,hi,rfl⟩
      have hu := (D.extension_of_simple hs hi).smul hd hs.1 r
      have hb' : ∀ q, |(r • S) q| ≤ |(r • H) q| := by
        intro q
        simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb q) (abs_nonneg _)
      simpa only [Pi.smul_apply,smul_eq_mul,eNorm_mul] using
        (hu.mean_bound hd (hs.1.smul _)).trans ((D.mean_mono hb').trans h)
    intro h
    refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
      iSup_le fun I => iSup_le fun hi => ?_
    obtain ⟨he,hb'⟩ := scale_test hb
    have hg := hs.smul r⁻¹
    obtain ⟨J,hj⟩ := D.exists_value _ hg
    have hu := (D.extension_of_simple hg hj).smul hd hg.1 r
    rw [he] at hu
    have hi' := (D.extension_of_simple hs hi).unique hu hs.1
    refine (lintegral_congr_ae ?_).trans_le (h _ ⟨_,_,hg,hb',hj,rfl⟩)
    filter_upwards [hi'] with ω hω
    simp only [hω,Pi.smul_apply,smul_eq_mul,eNorm_mul]
  rw [hd.scaling_iff hp,tail_criterion hm hw (fun r h => eNorm_ne_zero.mpr h.ne')
    (fun _ => eNorm_ne_top) he]
  apply forall_congr' fun ε => forall_congr' fun _ => exists_congr fun b => and_congr_right fun _ => ?_
  exact ⟨fun h S hs hb I hi => h _ ⟨S,I,hs,hb,hi,rfl⟩,by
    rintro h _ ⟨S,I,hs,hb,hi,rfl⟩
    exact h _ hs hb _ hi⟩

end SimpleRule
end LevyIntegration.Noise
