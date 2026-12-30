module

public import LevyIntegration.DaniellCalculus.Prefix

@[expose] public section

/-! # Uniform approximation of the integral with a left-limit multiplier -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

theorem IsProcess.exists_lag (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) :
    ∃ Z, D.IsProcess (lag d Y * H) Z ∧ ∀ ω, IsCadlag (fun t => Z t ω) := by
  have hp := (lag_predictable ha).mul hx.predictable
  have hi : D.LocallyIntegrable (lag d Y * H) := by
    intro t
    rcases (show 0 ≤ t from bot_le).eq_or_lt with rfl|ht
    · rw [upTo_initial]
      exact D.extension_zero.integrable
    obtain ⟨I,hi,_⟩ := h.laws.scalar_sums hx.predictable hx.integral ha hc
      (show 0 < (t:ℝ) from ht)
    rw [Real.toNNReal_coe] at hi
    exact hi.2.integrable
  obtain ⟨Z,hz,_,_,hr,_⟩ := (process_criterion h hp).mpr hi
  exact ⟨Z,hz,hr⟩

theorem IsProcess.step_integral (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hT : 0 < T) (n : ℕ) :
    D.Integral (leftStep d T Y n * H) (leftSum T Y X n (n+1)) :=
  h.laws.stepWeight (V := fun _ : Unit => Y) hx.integral (fun _ => ha)
    (continuous_apply ()) hT n

theorem IsProcess.step_process (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hT : 0 < T) (n : ℕ) :
    ∃ U, D.IsProcess (leftStep d T Y n * H) U ∧ (∀ ω, IsCadlag (fun t => U t ω)) ∧
      ∀ᵐ ω ∂P, ∀ r ≤ n+1, U (itoNode T n r).toNNReal ω = leftSum T Y X n r ω := by
  have hi := hx.step_integral h ha hT n
  have hf : D.LocallyIntegrable (leftStep d T Y n * H) := fun t =>
    hi.2.integrable.mono h.continuous hi.1 (hi.1.upTo t) (abs_indicator_le _ _)
  obtain ⟨U,hu,_,_,hc,_⟩ := (process_criterion h hi.1).mpr hf
  refine ⟨U,hu,hc,ae_all_iff.mpr fun r => ?_⟩
  by_cases hr : r ≤ n+1
  · have he := (hu.value _).unique (hx.prefix h ha hT hr).2 (hu.predictable.upTo _)
    exact he.mono fun _ hw _ => hw
  exact ae_of_all _ fun _ hr' => (hr hr').elim

theorem IsProcess.step_mean (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) :
    Tendsto (fun n => D.mean (upTo T.toNNReal (leftStep d T Y n * H - lag d Y * H)))
      atTop (𝓝 0) := by
  have hp := (lag_predictable ha).mul hx.predictable
  refine (hx.value T.toNNReal).integrable.path_limit h.continuous h.local_test
    (hx.predictable.upTo _) (fun n => ((hx.step_integral h ha hT n).1.sub hp).upTo _) ?_
  filter_upwards [hc] with ω hω
  have ht (y : ST d) : Tendsto (fun n => leftStep d T Y n (y,ω)) atTop
      (𝓝 (upTo T.toNNReal (lag d Y) (y,ω))) :=
    stepWeight_tendsto (V := fun _ : Unit => Y) hT (continuous_apply ()) (fun _ => hω)
  obtain ⟨c,hb⟩ := stepWeight_bounded (d := d) (V := fun _ : Unit => Y)
    hT (continuous_apply ()) (fun _ => hω)
  constructor
  · intro y
    by_cases hy : 0 < y.1 ∧ y.1 ≤ (T.toNNReal:ℝ)
    · have hl := (ht y).mul_const (H (y,ω))
      simpa only [upTo,indicator,mem_ofPred_eq,hy,and_self,ite_true,Pi.sub_apply,Pi.mul_apply,sub_self]
        using hl.sub (tendsto_const_nhds (x := lag d Y (y,ω)*H (y,ω)))
    simp only [upTo,indicator,mem_ofPred_eq,hy,ite_false]
    simp
  refine ⟨c+c,fun n y => ?_⟩
  by_cases hy : 0 < y.1 ∧ y.1 ≤ (T.toNNReal:ℝ)
  · have hb' : ∀ m, |leftStep d T Y m (y,ω)| ≤ c := fun m => hb m y
    have he : |lag d Y (y,ω)| ≤ c := by
      simpa only [upTo,indicator,mem_ofPred_eq,hy,and_self,ite_true] using le_of_tendsto' (ht y).abs hb'
    simp only [upTo,indicator,mem_ofPred_eq,hy,and_self,ite_true,Pi.mul_apply,Pi.sub_apply,
      ← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb' n) he)) (abs_nonneg _)
  simp only [upTo,indicator,mem_ofPred_eq,hy,ite_false]
  simp

theorem IsProcess.left_sums_ucp (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hz : D.IsProcess (lag d Y * H) Z) (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω))
    (hT : 0 < T) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ r ≤ n+1,
      ε < |leftSum T Y X n r ω - realPath Z ω (itoNode T n r)|}) atTop (𝓝 0) := by
  choose U hu hca hv using hx.step_process h ha hT
  have hl := hz.ucp_of_regular h hr hu (fun n => ae_of_all _ fun ω =>
    (hca n ω).isRightContinuous) _ (hx.step_mean h ha hc hT) he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
    fun n => measure_mono_ae ?_
  filter_upwards [hv n] with ω hω
  rintro ⟨r,hr',hw⟩
  refine ⟨_,Real.toNNReal_mono (itoNode_mem hT hr').2,?_⟩
  rw [hω r hr']
  exact hw

end SimpleRule
end LevyIntegration.Noise
