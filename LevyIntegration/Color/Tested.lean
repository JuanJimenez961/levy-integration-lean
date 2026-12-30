module

public import LevyIntegration.Color.Mean
import all LevyIntegration.Continuity

@[expose] public section

/-! # Testing a possibly signed kernel on the convolution domain -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

theorem cap_color_le_tested (hk : Measurable κ) (hp : ξ.Predictable H)
    (hc : Convolvable κ H P) :
    capEnergy (color κ H) P ≤ testedEnergy ξ κ H := by
  let _ := ξ.isProbability
  obtain ⟨F,hf,hb,_,ht⟩ := ξ.simple_dominated hp
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have ha : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, Integrable (fun x => H ((y.1,x),ω) * κ (y.2-x)) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hc)
  let U := fun n => color κ (F n)
  have hm n : Measurable (fun ω => min 1 (pathEnergy (U n) ω)) :=
    measurable_const.min (measurable_pathEnergy ((hf n).1.color hk))
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) (μ := P) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n =>
      cap_le_tested κ (hf n) (hb n)).frequently))
  filter_upwards [ha] with ω hω
  have hm' n : Measurable (fun y => energyDensity (U n) (y,ω)) :=
    (((hf n).1.color hk).measurable.comp measurable_prodMk_right).eNorm.pow_const _
  have h : pathEnergy (color κ H) ω ≤ liminf (fun n => pathEnergy (U n) ω) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm')
    filter_upwards [hω] with y hy
    have hl : Tendsto (fun n => U n (y,ω)) atTop (𝓝 (color κ H (y,ω))) := by
      have hm'' (n) : Measurable (fun x => F n ((y.1,x),ω) * κ (y.2-x)) :=
        ((hf n).1.measurable.comp ((measurable_const.prodMk measurable_id).prodMk
          measurable_const)).mul (hk.comp (measurable_const.sub measurable_id))
      refine tendsto_integral_of_dominated_convergence _ (fun n => (hm'' n).aestronglyMeasurable)
        hy.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · simp only [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (hb n _) (abs_nonneg _)
      · exact (ht ((y.1,x),ω)).mul_const _
    exact (hl.eNorm.ennrpow_const (2:ℝ)).liminf_eq.ge
  exact (min_le_min le_rfl h).trans_eq (inf_liminf (1:ℝ≥0∞))

theorem infinite_color_le_tested (hk : Measurable κ) (hκ : Integrable κ)
    (hp : ξ.Predictable H) (hc : Convolvable κ H P) (hs : ξ.SimpleField G) :
    P {ω | pathEnergy (color κ H) ω = ∞} ≤ testedEnergy ξ κ (H-G) := by
  let _ := ξ.isProbability
  have hg := simple_convolvable hk hκ hs
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have ha : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d,
      color κ (H-G) (y,ω) = (color κ H - color κ G) (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae (hc.color_sub hg))
  have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min
    (measurable_pathEnergy ((hp.sub hs.1).color hk))
  have h := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
  rw [one_mul] at h
  refine le_trans (measure_mono_ae ?_) (h.trans (cap_color_le_tested hk (hp.sub hs.1) (hc.sub hg)))
  filter_upwards [ha] with ω hω hh
  change 1 ≤ min 1 (pathEnergy (color κ (H-G)) ω)
  suffices he : pathEnergy (color κ (H-G)) ω = ∞ by rw [he,min_eq_left le_top]
  by_contra hne
  have hm' : Measurable (fun y => energyDensity (color κ G) (y,ω)) :=
    ((hs.1.color hk).measurable.comp measurable_prodMk_right).eNorm.pow_const _
  apply (show pathEnergy (color κ H) ω ≠ ∞ from ?_) hh
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (ENNReal.add_ne_top.mpr ⟨hne,simple_color_energy hk hκ hs ω⟩)) ?_
  unfold pathEnergy
  rw [← lintegral_add_right _ hm',← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono_ae
  filter_upwards [hω] with y hy
  simp only [energyDensity,hy,Pi.sub_apply]
  exact sq_difference_le _ _

end GaussianWhite
end LevyIntegration.Noise
