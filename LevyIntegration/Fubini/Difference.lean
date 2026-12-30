module

public import LevyIntegration.Fubini.Predictable
public import LevyIntegration.Process.MarkedDominated

@[expose] public section

/-! # Linearity for compensated predictable mark fields in L² -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : α → Field d Ω} {R U : α → MarkField d Ω}

variable {F G : MarkField d Ω} {I J : Ω → ℝ}

theorem RealPredictable.square_finite (hp : ξ.RealPredictable F)
    (hf : MemLp (uncurry F) 2 (P.prod ξ.intensity)) :
    (∫⁻ ω, ∫⁻ a, ‖F ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
    hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofNat,lintegral_prod _ (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable]
    at h
  exact h.ne

theorem RealPredictable.first_iff (hp : ξ.RealPredictable F) :
    Integrable (uncurry F) (P.prod ξ.intensity) ↔
      (∫⁻ ω, ∫⁻ a, ‖F ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  simp only [Integrable,hp.measurable.aestronglyMeasurable,true_and,hasFiniteIntegral_def,
    lintegral_prod _ hp.measurable.eNorm.aemeasurable,lt_top_iff_ne_top]
  rfl

theorem RealPredictable.centered_sub (hp : ξ.RealPredictable F) (hq : ξ.RealPredictable G)
    (hf : Integrable (uncurry F) (P.prod ξ.intensity))
    (hg : Integrable (uncurry G) (P.prod ξ.intensity)) :
    ξ.centered (F-G) =ᵐ[P] ξ.centered F - ξ.centered G := by
  have hf' := hp.first_iff.mp hf
  have hg' := hq.first_iff.mp hg
  filter_upwards [hp.integrable_sample hf',hq.integrable_sample hg',
    hp.integrable_path hf',hq.integrable_path hg'] with ω h₁ h₂ h₃ h₄
  simp only [centered,Pi.sub_apply]
  rw [integral_sub h₁ h₂,integral_sub h₃ h₄,sub_sub_sub_comm]

private theorem bound (n : ℕ) (x y : ℝ) :
    ‖above n x - above n y - (x-y)‖ₑ ≤ 1 * ‖‖x‖ + ‖y‖‖ₑ := by
  have h (z : ℝ) : ‖above n z - z‖ ≤ ‖z‖ := by
    unfold above
    split <;> simp
  rw [one_mul,← ofReal_norm,← ofReal_norm,sub_sub_sub_comm,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (h x) (h y)))

theorem CompensatedL2.sub (hi : ξ.CompensatedL2 F I) (hj : ξ.CompensatedL2 G J)
    (hp : ξ.RealPredictable F) (hq : ξ.RealPredictable G)
    (hf : MemLp (uncurry F) 2 (P.prod ξ.intensity))
    (hg : MemLp (uncurry G) 2 (P.prod ξ.intensity)) :
    ξ.CompensatedL2 (F-G) (I-J) := by
  have := ξ.isProbability
  let D : MarkField d Ω := fun ω a => ‖F ω a‖ + ‖G ω a‖
  have hd : ξ.RealPredictable D :=
    ⟨hp.measurable.norm.add hq.measurable.norm,
      (hp.realtest (f := norm) measurable_id.norm).predictable.add
        (hq.realtest (f := norm) measurable_id.norm).predictable⟩
  have he := hd.square_finite (hf.norm.add hg.norm)
  have hF := hp.square_finite hf
  have hG := hq.square_finite hg
  have h₁ (n) := (hp.truncate n).first_iff.mpr (retain_first_finite (by norm_num) n hF)
  have h₂ (n) := (hq.truncate n).first_iff.mpr (retain_first_finite (by norm_num) n hG)
  let U := fun n => retain F n - retain G n
  have hu (n) : ξ.RealPredictable (U n) := (hp.truncate n).difference (hq.truncate n)
  have hf₁ n := (hu n).first_iff.mp ((h₁ n).sub (h₂ n))
  obtain ⟨K,hK⟩ := exists_compensated (hp.difference hq)
    ((hp.difference hq).square_finite (hf.sub hg))
  have hl := hK.dominated_limit (hp.difference hq) hd he hu hf₁ ENNReal.one_ne_top
    (fun n ω a => bound n (F ω a) (G ω a)) (ae_of_all _ fun ω a => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_above (F ω a),eventually_above (G ω a)] with n hx hy
      simp [U,retain,hx,hy])
  have ht := measure_of_square_limit (fun n => ξ.centered_aemeasurable (hu n) (hf₁ n)) hK.1 hl
  have hx := tendstoInMeasure_sub_real (hi.converges hp hF) (hj.converges hq hG)
  exact hK.congr_right (tendstoInMeasure_ae_unique ht
    (hx.congr (fun n => ((hp.truncate n).centered_sub (hq.truncate n) (h₁ n) (h₂ n)).symm)
      EventuallyEq.rfl))

end LevyIntegration.Noise
