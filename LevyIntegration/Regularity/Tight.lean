module

public import LevyIntegration.Rules.Maximal

@[expose] public section

/-! # Tightness of integrals dominated by a single field

This applies to predictable strategies sampled on any sequence of finite
grids. No integrability of the terminal random variable is assumed.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

theorem DaniellIntegrable.scale (hi : D.DaniellIntegrable H) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) :
    Tendsto (fun k : ℕ => D.mean ((1 / (k+1:ℝ)) • H)) atTop (𝓝 0) := by
  refine hi.dominated hd hp (fun k => hp.smul _) (fun k z => ?_) (fun z => ?_)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / (k+1:ℝ))]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr (by simp))
  · simpa only [Pi.smul_apply,smul_eq_mul,zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (H z)

theorem Extension.tail (hi : D.Extension G I) (hd : D.OrderContinuousOnSimple)
    (hg : ξ.Predictable G) (hb : ∀ z, |G z| ≤ |H z|) (k : ℕ) :
    P {ω | (k:ℝ)+1 ≤ |I ω|} ≤ D.mean ((1 / (k+1:ℝ)) • H) := by
  let c := 1 / (k+1:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hu := hi.smul hd hg c
  have hm : AEMeasurable (fun ω => min 1 ‖(c • I) ω‖ₑ) P :=
    aemeasurable_const.min hu.aemeasurable.eNorm
  have hl := meas_ge_le_lintegral_div hm one_ne_zero ENNReal.one_ne_top
  rw [div_one] at hl
  refine (measure_mono ?_).trans (hl.trans ((hu.mean_bound hd (hg.smul c)).trans
    (D.mean_mono fun z => ?_)))
  · intro ω hω
    change 1 ≤ min 1 ‖(c • I) ω‖ₑ
    refine le_min le_rfl ?_
    rw [Pi.smul_apply,smul_eq_mul,Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos hc]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      (1:ℝ) = c * ((k:ℝ)+1) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hω hc.le
  · simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

theorem DaniellIntegrable.no_escape (hi : D.DaniellIntegrable H) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (hf : ∀ n, ξ.Predictable (F n)) (hk : ∀ n, D.Extension (F n) (K n))
    (hb : ∀ n z, |F n z| ≤ |H z|) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n => |K n ω|) atTop atTop := by
  rw [ae_iff]
  simp only [not_not]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto' (hi.scale hd hp) fun k => ?_)
  let A := fun i : ℕ => {ω | ∀ n ≥ i, (k:ℝ)+1 ≤ |K n ω|}
  have hm : Monotone A := fun _ _ hij _ h n hn => h n (hij.trans hn)
  refine (measure_mono (t := ⋃ i, A i) ?_).trans ?_
  · intro ω hω
    exact mem_iUnion.mpr (eventually_atTop.mp (hω.eventually (eventually_ge_atTop _)))
  rw [hm.measure_iUnion]
  exact iSup_le fun i => (measure_mono (s := A i) (t := {ω | (k:ℝ)+1 ≤ |K i ω|}) fun _ h => h i le_rfl).trans
    ((hk i).tail hd (hf i) (hb i) k)

end SimpleRule
end LevyIntegration.Noise
