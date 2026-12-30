module

public import LevyIntegration.Estimates.PowerClock
public import LevyIntegration.Variance.Mean
import all LevyIntegration.PowerIntegral

@[expose] public section

/-! # Zero expectation without finite variance -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {p q : ℝ} {t : ℝ≥0} {I J : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

theorem MomentAssumptions.limit (h : ξ.MomentAssumptions q) (hp : ξ.Predictable H)
    (hi : ξ.IsIntegral H I) (he : ξ.momentRate q * fieldPower q H P ≠ ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => ξ.retainedSum q (jump H) (φ n) ω) atTop (𝓝 (I ω)) := by
  obtain ⟨φ,hφ,ht⟩ := hi.2.exists_seq_tendsto_ae
  have ha : ξ.Agrees H (jump H) univ := by
    filter_upwards with ω
    exact fun _ => ⟨ae_of_all _ fun _ => rfl,by simp [jump]⟩
  refine ⟨φ,hφ,?_⟩
  simpa only [Measure.restrict_univ,h.localDrift_zero,sub_zero] using
    retained_limit h.pos hp hi hp.jump MeasurableSet.univ ha
      ((jump_power hp h.pos).trans_ne he) hφ.tendsto_atTop ht

theorem MomentAssumptions.memLp (h : ξ.MomentAssumptions q) (hp : ξ.Predictable H)
    (hi : ξ.IsIntegral H I) (he : ξ.momentRate q * fieldPower q H P ≠ ∞) : MemLp I (ENNReal.ofReal q) P := by
  obtain ⟨C,hC⟩ := h.estimate
  change eLpNorm I _ P < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr h.pos).ne'
    ENNReal.ofReal_ne_top (hi.aemeasurable hp).aestronglyMeasurable,
    ENNReal.toReal_ofReal h.pos.le]
  refine lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ?_ (hC hp hi))
  rw [mul_assoc]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top he

theorem MomentAssumptions.mean_zero (h : ξ.MomentAssumptions q) (hq : 1 ≤ q)
    (hp : ξ.Predictable H) (hi : ξ.IsIntegral H I) (he : ξ.momentRate q * fieldPower q H P ≠ ∞) :
    (∫ ω, I ω ∂P) = 0 := by
  let R := jump H
  let S : MarkField d Ω := fun ω a => χ (R ω a)
  let L := ξ.centered (retain R 0)
  have hf := (jump_power hp h.pos).trans_ne he
  have hs : ξ.RealPredictable S := hp.jump.realtest measurable_χ
  have h₂ : (∫⁻ ω, ∫⁻ a, ‖S ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top hf (lintegral_mono fun _ =>
      lintegral_mono fun _ => small_jump_square h.le_two _)
  obtain ⟨Y,hY⟩ := exists_compensated hs h₂
  have hL := centered_mean (hp.jump.truncate 0) (retain_first_finite hq 0 hf)
  have ht : TendstoInMeasure P (fun j => ξ.centered (retain R j)) atTop (Y + L) := by
    have ht' : TendstoInMeasure P (fun j => ξ.centered (retain S j) + L) atTop (Y + L) := by
      have hv := hY.converges hs h₂
      rw [tendstoInMeasure_iff_norm] at hv ⊢
      simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hv
    exact ht'.congr (fun j => (centered_retain_split hq hp.jump hf h₂ j).symm) EventuallyEq.rfl
  obtain ⟨φ,hφ,hu⟩ := h.limit hp hi he
  obtain ⟨ψ,hψ,hv⟩ := (ht.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have hr : I =ᵐ[P] Y + L := by
    filter_upwards [hu,hv] with ω hω hω'
    simp only [retainedSum,ite_eq_left hq] at hω
    exact tendsto_nhds_unique (hω.comp hψ.tendsto_atTop) hω'
  rw [integral_congr_ae hr,integral_add' hY.integrable hL.1,hY.mean_zero hs h₂,hL.2,add_zero]

end LevyIntegration.Noise
