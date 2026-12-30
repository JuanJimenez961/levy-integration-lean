module

public import LevyIntegration.Color.Extraction
import all LevyIntegration.Continuity

@[expose] public section

/-! # Estimates and uniqueness for limits in capped space-time energy -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

variable {F : ℕ → Field d Ω}

theorem cap_sub_comm (H G : Field d Ω) (P : Measure Ω) :
    capEnergy (H-G) P = capEnergy (G-H) P := by
  simp only [capEnergy,pathEnergy,energyDensity,Pi.sub_apply,Real.eNorm_eq_ofReal_abs,
    abs_sub_comm (H _) (G _)]

theorem pathEnergy_triangle (H G : Field d Ω) (hp : ξ.Predictable G) (ω) :
    pathEnergy H ω ≤ 2 * (pathEnergy (H-G) ω + pathEnergy G ω) := by
  have hm : Measurable (fun y => energyDensity G (y,ω)) :=
    (hp.measurable.comp measurable_prodMk_right).eNorm.pow_const _
  unfold pathEnergy
  rw [← lintegral_add_right _ hm,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun y => sq_difference_le (H (y,ω)) (G (y,ω))

private theorem capped_triangle {x y z : ℝ≥0∞} (h : x ≤ 2 * (y+z)) :
    min 1 x ≤ 2 * (min 1 y + min 1 z) := by
  have ht : (1:ℝ≥0∞) ≤ 2 * 1 := by norm_num
  rcases le_total 1 y with hy|hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans (ht.trans (mul_le_mul' le_rfl le_self_add))
  rcases le_total 1 z with hz|hz
  · rw [min_eq_left hz]
    exact (min_le_left _ _).trans (ht.trans (mul_le_mul' le_rfl le_add_self))
  rw [min_eq_right hy,min_eq_right hz]
  exact (min_le_right _ _).trans h

theorem cap_triangle_le (H : Field d Ω) (hp : ξ.Predictable G) :
    capEnergy H P ≤ 2 * (capEnergy (H-G) P + capEnergy G P) := by
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min (measurable_pathEnergy hp)
  unfold capEnergy
  rw [← lintegral_add_right _ hm,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun ω => capped_triangle (pathEnergy_triangle H G hp ω)

theorem cap_sub_triangle (H G : Field d Ω) (hp : ξ.Predictable G) {K : Field d Ω}
    (hk : ξ.Predictable K) :
    capEnergy (H-G) P ≤ 2 * (capEnergy (H-K) P + capEnergy (K-G) P) := by
  simpa only [sub_sub_sub_cancel_right] using cap_triangle_le (H-G) (hk.sub hp)

theorem cap_fatou (hf : ∀ n, ξ.Predictable (F n))
    (ht : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, Tendsto (fun n => F n (y,ω)) atTop (𝓝 (H (y,ω)))) :
    capEnergy H P ≤ liminf (fun n => capEnergy (F n) P) atTop := by
  have hm n : Measurable (fun ω => min 1 (pathEnergy (F n) ω)) :=
    measurable_const.min (measurable_pathEnergy (hf n))
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm)
  filter_upwards [ht] with ω hω
  have hm' n : Measurable (fun y => energyDensity (F n) (y,ω)) :=
    ((hf n).measurable.comp measurable_prodMk_right).eNorm.pow_const _
  have h : pathEnergy H ω ≤ liminf (fun n => pathEnergy (F n) ω) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm')
    filter_upwards [hω] with y hy
    exact (hy.eNorm.ennrpow_const (2:ℝ)).liminf_eq.ge
  exact (min_le_min le_rfl h).trans_eq (inf_liminf (1:ℝ≥0∞))

theorem cap_zero_ae (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hz : capEnergy (H-G) P = 0) :
    H =ᵐ[(base d).prod P] G := by
  let _ := ξ.isProbability
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min (measurable_pathEnergy (hp.sub hg))
  have ht := (lintegral_eq_zero_iff hm).mp hz
  have he : MeasurableSet {z | H z = G z} := measurableSet_eq_fun hp.measurable hg.measurable
  refine (Measure.ae_prod_iff_ae_ae he).mpr
    ((Measure.ae_ae_comm (p := fun y ω => H (y,ω) = G (y,ω)) he).mpr ?_)
  filter_upwards [ht] with ω hω
  have h : pathEnergy (H-G) ω = 0 := by
    change min 1 (pathEnergy (H-G) ω) = 0 at hω
    rcases min_choice (1:ℝ≥0∞) (pathEnergy (H-G) ω) with h|h
    · rw [h] at hω
      exact (one_ne_zero hω).elim
    · exact h.symm.trans hω
  have hm' : Measurable (fun y => energyDensity (H-G) (y,ω)) :=
    ((hp.sub hg).measurable.comp measurable_prodMk_right).eNorm.pow_const _
  filter_upwards [(lintegral_eq_zero_iff hm').mp h] with y hy
  simpa only [energyDensity,Pi.sub_apply,ENNReal.rpow_two,Pi.zero_apply,
    sq_eq_zero_iff,eNorm_eq_zero,sub_eq_zero] using hy

end GaussianWhite
end LevyIntegration.Noise
