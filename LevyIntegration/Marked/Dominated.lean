module

public import LevyIntegration.Marked.Upper
public import LevyIntegration.Marked.Algebra

@[expose] public section

/-! # Dominated convergence for compensated marks with pathwise finite energy -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

variable {Q : ℕ → MarkField d Ω} {Z : ℕ → Ω → ℝ}

theorem markCap_limit (hf : ∀ᵐ ω ∂P, ξ.markMass markSquare S ω ≠ ∞)
    (hq : ∀ n, ξ.RealPredictable (Q n)) (hb : ∀ n ω a, |Q n ω a| ≤ |S ω a|)
    (ht : ∀ ω a, Tendsto (fun n => Q n ω a) atTop (𝓝 0)) :
    Tendsto (fun n => ξ.markCap markSquare (Q n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  have h : ∀ᵐ ω ∂P, Tendsto (fun n => ξ.markMass markSquare (Q n) ω) atTop (𝓝 0) := by
    filter_upwards [hf] with ω hω
    suffices hh : Tendsto (fun n => ξ.markMass markSquare (Q n) ω) atTop
        (𝓝 (∫⁻ _ : Mark d, (0:ℝ≥0∞) ∂ξ.intensity)) by simpa using hh
    refine tendsto_lintegral_of_dominated_convergence (fun a => markSquare (S ω a))
      (fun n => markSquare_meas.comp ((hq n).path ω)) (fun n => ae_of_all _ fun a => ?_) hω
      (ae_of_all _ fun a => ?_)
    · simp only [markSquare,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hb n ω a)) (by norm_num)
    · simpa only [markSquare,eNorm_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
        using (ht ω a).eNorm.ennrpow_const (2:ℝ)
  suffices hh : Tendsto (fun n => ξ.markCap markSquare (Q n)) atTop
      (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) by simpa using hh
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_const.min ((hq n).markMass markSquare_meas))
    (fun n => ae_of_all _ fun ω => min_le_left _ _) (by simp) ?_
  filter_upwards [h] with ω hω
  simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω

theorem LocalCompensated.tendsto (hi : ξ.LocalCompensated R I)
    (hz : ∀ n, ξ.LocalCompensated (Q n) (Z n))
    (hf : ∀ᵐ ω ∂P, ξ.markMass markSquare S ω ≠ ∞)
    (hb : ∀ n ω a, |Q n ω a - R ω a| ≤ |S ω a|)
    (ht : ∀ ω a, Tendsto (fun n => Q n ω a - R ω a) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop I := by
  have hu (n) := (hz n).sub hi
  have hl := markCap_limit hf (fun n => (hu n).predictable) hb ht
  have hc := hl.add (hl.ennrpow_const (1/2:ℝ))
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),zero_add] at hc
  have he : TendstoInMeasure P (fun n => Z n - I) atTop (fun _ => 0) :=
    in_measure_of_mean (fun n => (hu n).measurable)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le)
        (fun n => (hu n).cap_bound))
  rw [tendstoInMeasure_iff_norm] at he ⊢
  exact fun ε hε => by simpa only [Pi.sub_apply,sub_zero] using he ε hε

end LevyIntegration.Noise
