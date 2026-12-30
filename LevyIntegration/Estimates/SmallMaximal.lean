module

public import LevyIntegration.Estimates.PowerMartingale

@[expose] public section

/-! # Maximal estimates at and below the first moment -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

open MaximalInequality
variable {s : ℝ≥0}

theorem runningSup_rpow_le_ae (hq : 0 < q)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) {D : Ω → ℝ≥0∞}
    (h : ∀ s ≤ t, ∀ᵐ ω ∂P, ‖X s ω‖ₑ ^ q ≤ D ω) :
    ∀ᵐ ω ∂P, runningSup X t ω ^ q ≤ D ω := by
  have hc (S : Finset ℝ≥0) (hs : ∀ r ∈ S, r ≤ t) :
      ∀ᵐ ω ∂P, ENNReal.ofReal (peak X S ω) ^ q ≤ D ω := by
    induction S using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hq]
    | @insert r S _ ih =>
      filter_upwards [ih (fun u hu => hs _ (Finset.mem_insert_of_mem hu)),
        h r (hs _ (Finset.mem_insert_self _ _))] with ω hω hu
      rw [peak_insert]
      rcases le_total |X r ω| (peak X S ω) with hl|hl
      · rwa [max_eq_right hl]
      rwa [max_eq_left hl,← Real.eNorm_eq_ofReal_abs]
  filter_upwards [hr,ae_all_iff.mpr (fun n => hc _ (sampleTimes_le t n))] with ω hω ha
  rw [runningSup_eq hω,ENNReal.iSup_rpow_of_pos hq]
  exact iSup_le ha

omit m in
private theorem jump_power_mono (s : ℝ≥0) (hst : s ≤ t) (H : Field d Ω) (ω : Ω) (hq : 0 < q)
    (μ : Measure (Mark d)) (n : ℕ) :
    (∫⁻ a, ‖retain (jump (upTo s H)) n ω a‖ₑ ^ q ∂μ) ≤
      ∫⁻ a, ‖jump (upTo t H) ω a‖ₑ ^ q ∂μ := by
  refine lintegral_mono fun a => ENNReal.rpow_le_rpow ((above_le _ _).trans ?_) hq.le
  simp only [jump,eNorm_mul,Real.eNorm_eq_ofReal_abs]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (abs_upTo_le hst H _)) le_rfl

theorem MomentAssumptions.small_bound (h : ξ.MomentAssumptions q) (hq : q ≤ 1)
    (hp : ξ.Predictable H) (hx : ξ.IsIntegralProcess H X)
    (he : ξ.momentRate q * fieldPower q (upTo t H) P ≠ ∞)
    (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ‖X s ω‖ₑ ^ q ≤
      (∫⁻ a, ‖jump (upTo t H) ω a‖ₑ ^ q ∂ξ.N ω) +
        if 1 ≤ q then ∫⁻ a, ‖jump (upTo t H) ω a‖ₑ ^ q ∂ξ.intensity else 0 := by
  have hf := ne_top_of_le_ne_top he
    (mul_le_mul' le_rfl (fieldPower_mono h.pos P (abs_upTo_le hst H)))
  obtain ⟨φ,_,hφ⟩ := h.limit (hp.upTo s) (hx s) hf
  filter_upwards [hφ,ξ.ae_null_of_lt_one] with ω hω hN
  apply le_of_tendsto (hω.eNorm.ennrpow_const q)
  refine Eventually.of_forall fun n => ?_
  have hs := (hp.upTo s).jump.truncate (φ n)
  have h₁ := jump_power_mono s hst H ω h.pos (ξ.N ω) (φ n)
  by_cases hu : 1 ≤ q
  · have h₂ := jump_power_mono s hst H ω h.pos ξ.intensity (φ n)
    have heq := le_antisymm hq hu
    simp only [retainedSum,ite_eq_left (le_refl (1:ℝ)),centered,heq,ENNReal.rpow_one] at h₁ h₂ ⊢
    exact eNorm_sub_le.trans (add_le_add ((eNorm_integral_le_lintegral_eNorm _).trans h₁)
      ((eNorm_integral_le_lintegral_eNorm _).trans h₂))
  simp only [retainedSum,ite_eq_right hu,add_zero]
  exact (eNorm_integral_rpow_le_of_null_of_lt_one hN h.pos hq (hs.path ω)).trans h₁

theorem MomentAssumptions.maximal_small (h : ξ.MomentAssumptions q) (hq : q ≤ 1)
    (hp : ξ.Predictable H) (hx : ξ.IsIntegralProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun u => X u ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ q ∂P) ≤
      (if 1 ≤ q then 2 else 1) * (ξ.momentRate q * fieldPower q (upTo t H) P) := by
  by_cases he : ξ.momentRate q * fieldPower q (upTo t H) P = ∞
  · rw [he,ENNReal.mul_top (by split <;> norm_num)]
    exact le_top
  refine (lintegral_mono_ae (runningSup_rpow_le_ae h.pos hr
    (fun _ hs => h.small_bound hq hp hx he hs))).trans ?_
  have hm := (hp.upTo t).jump.test_enn (f := fun x => ‖x‖ₑ ^ q) (by fun_prop)
  by_cases hu : 1 ≤ q
  · simp only [ite_eq_left hu]
    rw [lintegral_add_left' hm.aemeasurable,ξ.compensation hm,jump_power (hp.upTo t) h.pos,two_mul]
  simp only [ite_eq_right hu,add_zero,one_mul]
  rw [ξ.compensation hm,jump_power (hp.upTo t) h.pos]

/-- At the endpoint q the uncompensated estimate has constant one for
q < 1. Compensation costs at most a factor two at q = 1. For 1 < q ≤ 2
we use Doob's inequality after stopping at the requested horizon. -/
theorem MomentAssumptions.maximal (h : ξ.MomentAssumptions q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {H : Field d Ω} {X : ℝ≥0 → Ω → ℝ}, ξ.Predictable H →
      ξ.IsIntegralProcess H X → (∀ᵐ ω ∂P, IsRightContinuous (fun s => X s ω)) →
      ∀ t, (∫⁻ ω, runningSup X t ω ^ q ∂P) ≤
        C * (ξ.momentRate q * fieldPower q (upTo t H) P) := by
  rcases le_or_gt q 1 with hq|hq
  · exact ⟨_,by split <;> norm_num,fun hp hx hr t => h.maximal_small hq hp hx hr t⟩
  obtain ⟨K,hK⟩ := h.estimate
  let C := ENNReal.ofReal ((q/(q-1)) ^ q)
  refine ⟨1 + C * K,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top⟩,?_⟩
  intro H X hp hx hr t
  by_cases he : ξ.momentRate q * fieldPower q (upTo t H) P = ∞
  · rw [he,ENNReal.mul_top (by simp)]
    exact le_top
  refine (h.doob hq hp hx hr he).trans ((mul_le_mul' le_rfl (hK (hp.upTo t) (hx t))).trans ?_)
  rw [add_mul,mul_assoc,mul_assoc]
  exact le_add_self

end LevyIntegration.Noise
