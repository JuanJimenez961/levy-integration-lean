module

public import LevyIntegration.DoleansDade.Process
public import LevyIntegration.Ito.Scalar

@[expose] public section

/-! # The Doléans–Dade equation with integrable marks -/

open MeasureTheory Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

def ddLog (ξ : Noise d P) (R : MarkField d Ω) (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  M t ω - ξ.ddClock R t ω

def ddRawLog (ξ : Noise d P) (R : MarkField d Ω) :=
  ξ.ddLog R (fun t => ξ.centered (markUpTo t R))

theorem ddLog_left {ω : Ω} (hs : SimpleSample (ξ.N ω))
    (hi : Integrable (fun a => logGap (R ω a)) (ξ.N ω))
    (hj : ∀ t : ℝ≥0, Tendsto (fun s => M s ω) (𝓝[<] t)
      (𝓝 (M t ω - sliceValue (ξ.N ω) (R ω) t))) (t : ℝ≥0) :
    Tendsto (fun s => ξ.ddLog R M s ω) (𝓝[<] t)
      (𝓝 (ξ.ddLog R M t ω - log (1 + sliceValue (ξ.N ω) (R ω) t))) := by
  have he := (hj t).sub (rawPath_limits hi t).2
  rw [hs.slice_transform _ _ logGap_zero,sub_sub_sub_comm,logGap,sub_sub_cancel] at he
  exact he

omit m in
theorem leftEval_bound {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {b t : ℝ≥0} {A : ℝ}
    (hb : ∀ u ≤ b, ‖X u ω‖ ≤ A) (ht : 0 < t) (hle : t ≤ b)
    {x : ℝ} (hl : Tendsto (fun u => X u ω) (𝓝[<] t) (𝓝 x)) :
    ‖leftEval X t ω‖ ≤ A := by
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [leftEval_eq_of_tendsto ht hl]
  apply le_of_tendsto hl.norm
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hb u ((show u < t from hu).le.trans hle)

set_option maxHeartbeats 600000 in
/-- For finite first moment the compensated identity follows pathwise by applying
the secant chain rule to the log sum and the original compensator. A bounded
derivative is needed only for the auxiliary test on the range of this path. -/
theorem ddRawLog_equation {ω : Ω} (hn : ∀ a, 0 ≤ R ω a) (hm : Measurable (R ω))
    (hs : SimpleSample (ξ.N ω)) (hz : ξ.N ω (markTime ⁻¹' Iic 0) = 0)
    (hi : Integrable (R ω) ξ.intensity) (hr : Integrable (R ω) (ξ.N ω))
    {t : ℝ≥0} (ht : 0 < t) {A B : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hB : ∀ x, ‖deriv g x‖ ≤ B)
    (he : ∀ x, ‖x‖ ≤ A → g x = exp x ∧ deriv g x = exp x)
    (hb : ∀ u ≤ t, ‖ξ.ddRawLog R u ω‖ ≤ A) :
    ξ.centered (markUpTo t (itoGradient g (ξ.ddRawLog R) R)) ω =
      exp (ξ.ddRawLog R t ω) - 1 := by
  let q := fun a => log (1 + R ω a)
  have mq : Measurable q := (measurable_const.add hm).log
  have iq : Integrable q (ξ.N ω) := by
    refine hr.mono' mq.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    dsimp only [q]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (hn a)))]
    exact sub_nonneg.mp (logGap_nonneg (hn a))
  let X s := timePrimitive markTime (ξ.N ω) q s - timePrimitive markTime ξ.intensity (R ω) s
  let L s := timePrelimit markTime (ξ.N ω) q s - timePrelimit markTime ξ.intensity (R ω) s
  have h0 : X 0 = 0 := by
    simp only [X,timePrimitive,Measure.restrict_eq_zero.mpr hz,
      Measure.restrict_eq_zero.mpr ξ.intensity_nonpositive_time,integral_zero_measure,sub_self]
  have hx (u : ℝ≥0) : ξ.ddRawLog R u ω = X u := by
    have h := congrArg (fun z => X u - z) h0
    dsimp only [X] at h
    rw [sub_sub_sub_comm, timePrimitive_sub measurable_markTime iq u.coe_nonneg,
      timePrimitive_sub measurable_markTime hi u.coe_nonneg,sub_zero] at h
    rw [ddRawLog,ddLog,ddClock,rawPath,centered,markUpTo,
      integral_indicator (measurable_markTime measurableSet_Ioc),
      integral_indicator (measurable_markTime measurableSet_Ioc)]
    change _ - (∫ a in markTime ⁻¹' Ioc 0 (u:ℝ), R ω a - q a ∂ξ.N ω) = _
    rw [integral_sub hr.integrableOn iq.integrableOn,← show _ = X u from h]
    ring
  have hj (s : ℝ) : X s - L s = sliceValue (ξ.N ω) q s := by
    rw [show X s = _ from rfl,show L s = _ from rfl,sub_sub_sub_comm,
      timePrimitive_sub_prelimit measurable_markTime iq,
      timePrimitive_sub_prelimit measurable_markTime hi,
      Measure.restrict_eq_zero.mpr (ξ.intensity_time_null s),integral_zero_measure,sub_zero]
    rfl
  have hl (s : ℝ) (h : s ∈ Ioc 0 (t:ℝ)) :
      leftEval (ξ.ddRawLog R) s.toNNReal ω = L s ∧ ‖L s‖ ≤ A := by
    have hpos := Real.toNNReal_pos.mpr h.1
    have hw := ddLog_left hs (hr.sub iq) (centered_left hi hr) s.toNNReal
    have hle : leftEval (ξ.ddRawLog R) s.toNNReal ω = L s := by
      rw [leftEval_eq_of_tendsto (M := ξ.ddRawLog R) hpos hw]
      change ξ.ddRawLog R _ ω - _ = _
      rw [hx,Real.coe_toNNReal _ h.1.le]
      have hh : sliceValue (ξ.N ω) q s = log (1 + sliceValue (ξ.N ω) (R ω) s) :=
        hs.slice_transform (R ω) (fun r => log (1+r)) (by simp) s
      rw [← hh,← hj,sub_sub_cancel]
    exact ⟨hle,hle ▸ leftEval_bound hb hpos (Real.toNNReal_le_iff_le_coe.mpr h.2) hw⟩
  let V := scalarTest t hg hB
  let S := markTime (d := d) ⁻¹' Ioc 0 (t:ℝ)
  let D := fun a : Mark d => V.secant (markTime a) (L (markTime a)) (X (markTime a))
  let U := itoGradient g (ξ.ddRawLog R) R ω
  have hu (a) (ha : a ∈ S) : U a = exp (L (markTime a)) * R ω a := by
    simp only [U,itoGradient,leftMark,(hl _ ha).1,(he _ (hl _ ha).2).2]
  have ha : (∫ a in S, D a * q a ∂ξ.N ω) = ∫ a in S, U a ∂ξ.N ω := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurable_markTime measurableSet_Ioc),
      ae_restrict_of_ae hs.carried] with a h ha
    have hq := (hj (markTime a)).trans (hs.sliceValue_at q a ha)
    have hh := V.secant_mul_sub (show markTime a ∈ Icc 0 (t:ℝ) from ⟨h.1.le,h.2⟩)
      (L (markTime a)) (X (markTime a))
    rw [hq] at hh
    have hb' := hb _ (Real.toNNReal_le_iff_le_coe.mpr h.2)
    rw [hx,Real.coe_toNNReal _ h.1.le] at hb'
    rw [hu a h]
    refine hh.trans ?_
    change g (X _) - g (L _) = _
    rw [(he _ hb').1,(he _ (hl _ h).2).1,sub_eq_iff_eq_add.mp hq,exp_add]
    dsimp only [q]
    rw [exp_log (by linarith [hn a])]
    ring
  have hd : (∫ a in S, D a * R ω a ∂ξ.intensity) = ∫ a in S, U a ∂ξ.intensity := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurable_markTime measurableSet_Ioc),
      ae_restrict_of_ae (sliceValue_zero_intensity hs ξ q)] with a h ha
    rw [hu a h]
    dsimp only [D]
    rw [sub_eq_zero.mp ((hj _).trans ha),V.secant_self]
    exact congrArg (· * R ω a) (he _ (hl _ h).2).2
  have hchain := timePrimitive_change_of_variables_two measurable_markTime mq hm iq hi
    (show 0 < (t:ℝ) from ht) V (X := X) (Xm := L) (fun _ => rfl) (fun _ => rfl)
  change g (X t) - g (X 0) = (∫ _s in Ioc 0 (t:ℝ), (0:ℝ)) +
    (∫ a in S, D a * q a ∂ξ.N ω) - ∫ a in S, D a * R ω a ∂ξ.intensity at hchain
  rw [ha,hd,integral_zero,zero_add,← hx,← NNReal.coe_zero,← hx 0,(he _ (hb _ le_rfl)).1,
    (he _ (hb 0 bot_le)).1,hx 0,NNReal.coe_zero,h0,exp_zero] at hchain
  rw [centered,markUpTo,integral_indicator (measurable_markTime measurableSet_Ioc),
    integral_indicator (measurable_markTime measurableSet_Ioc)]
  exact hchain.symm

end LevyIntegration.Noise
