module

public import LevyIntegration.Color.Necessity
public import LevyIntegration.Color.Mean

@[expose] public section

/-! # Dominated convergence for the absolute convolution and its squared energy -/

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

theorem absoluteColor_dominated (hk : Measurable κ) (hf : ∀ n, Measurable (F n))
    (hb : ∀ n z, |F n z| ≤ |H z|) (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0))
    {z : ST d × Ω} (he : absoluteColor κ H z ≠ ∞) :
    Tendsto (fun n => absoluteColor κ (F n) z) atTop (𝓝 0) := by
  have hm (n) : Measurable (fun x => ‖F n ((z.1.1,x),z.2)‖ₑ * ‖κ (z.1.2 - x)‖ₑ) :=
    ((hf n).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).eNorm.mul
      (hk.comp (measurable_const.sub measurable_id)).eNorm
  rw [← lintegral_zero (μ := (volume : Measure (Space d)))]
  refine tendsto_lintegral_of_dominated_convergence _ hm
    (fun n => ae_of_all _ fun x => mul_le_mul' ?_ le_rfl) he ?_
  · simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hb n ((z.1.1,x),z.2))
  refine ae_of_all _ fun x => ?_
  simpa only [eNorm_zero,zero_mul] using (ENNReal.Tendsto.mul_const (b := ‖κ (z.1.2-x)‖ₑ)
    (ht ((z.1.1,x),z.2)).eNorm (.inr eNorm_ne_top))

theorem absoluteEnergy_dominated (hk : Measurable κ) (hp : Measurable H)
    (hf : ∀ n, Measurable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0))
    {ω : Ω} (he : absoluteEnergy κ H ω ≠ ∞) :
    Tendsto (fun n => absoluteEnergy κ (F n) ω) atTop (𝓝 0) := by
  have hm (n) : Measurable (fun y => absoluteColor κ (F n) (y,ω) ^ (2:ℝ)) :=
    ((measurable_absoluteColor hk (hf n)).comp measurable_prodMk_right).pow_const _
  rw [← lintegral_zero (μ := base d)]
  refine tendsto_lintegral_of_dominated_convergence _ hm
    (fun n => ae_of_all _ fun y => ENNReal.rpow_le_rpow
      (absoluteColor_mono κ (hb n) (y,ω)) (by norm_num)) he ?_
  filter_upwards [ae_absoluteColor hk hp he] with y hy
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)] using
    (absoluteColor_dominated hk hf hb ht hy).ennrpow_const (2:ℝ)

theorem capAbsolute_dominated (hk : Measurable κ) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞)
    (hf : ∀ n, Measurable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => capAbsolute κ (F n) P) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  rw [← lintegral_zero (μ := P)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.min (measurable_absoluteEnergy hk (hf n)))
    (fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simp) ?_
  filter_upwards [he] with ω hω
  simpa using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min
    (absoluteEnergy_dominated hk hp.measurable hf hb ht hω)

theorem testedEnergy_dominated (hk : Measurable κ) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞)
    (hf : ∀ n, Measurable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => testedEnergy ξ κ (F n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (capAbsolute_dominated hk hp he hf hb ht) (fun _ => bot_le) (fun _ => tested_le_absolute ξ κ _)

theorem tested_eq_absolute (hk : Measurable κ) (hκ : Integrable κ)
    (hn : ∀ x, 0 ≤ κ x) (hp : ξ.Predictable H) :
    testedEnergy ξ κ H = capAbsolute κ H P := by
  obtain ⟨F,hf,hb,_,ht⟩ := ξ.simple_dominated hp
  refine le_antisymm (tested_le_absolute ξ κ H)
    ((capAbsolute_fatou hk (fun n => (hf n).1.measurable) ht).trans ?_)
  refine liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently
  unfold capAbsolute
  rw [absoluteEnergy_eq_of_nonneg hk hκ hn (hf n)]
  exact cap_le_tested κ (hf n).abs (fun z => by simpa only [abs_abs] using hb n z)

end GaussianWhite
end LevyIntegration.Noise
