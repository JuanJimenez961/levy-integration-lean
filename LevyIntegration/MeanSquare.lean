module

public import LevyIntegration.LocalMoment

@[expose] public section

/-!
# Mean square convergence

Pass to L² to obtain a limit of a mean square Cauchy sequence. A
representative of this limit is also a limit in measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem eLpNorm_two_formula {Y : Ω → ℝ} (hm : AEMeasurable Y P) :
    eLpNorm Y 2 P = (∫⁻ ω, ‖Y ω‖ₑ ^ (2:ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat]

private theorem square_eLpNorm_two {Y : Ω → ℝ} (hm : AEMeasurable Y P) :
    eLpNorm Y 2 P ^ (2:ℝ) = ∫⁻ ω, ‖Y ω‖ₑ ^ (2:ℝ) ∂P := by
  rw [eLpNorm_two_formula hm, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one]

private theorem eLpNorm_two_tendsto {ι : Type*} {l : Filter ι} {Y : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (Y i) P)
    (hs : Tendsto (fun i => ∫⁻ ω, ‖Y i ω‖ₑ ^ (2:ℝ) ∂P) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (Y i) 2 P) l (𝓝 0) := by
  simp_rw [eLpNorm_two_formula (hm _)]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using
    hs.ennrpow_const (1/2)

variable {X : ℕ → Ω → ℝ}

/-- A mean square Cauchy sequence of square integrable variables has a
square integrable limit. -/
theorem exists_square_limit [IsProbabilityMeasure P]
    (hm : ∀ n, AEMeasurable (X n) P)
    (hf : ∀ n, (∫⁻ ω, ‖X n ω‖ₑ ^ (2:ℝ) ∂P) ≠ ∞)
    (hc : Tendsto (fun j : ℕ × ℕ => ∫⁻ ω, ‖X j.1 ω - X j.2 ω‖ₑ ^ (2:ℝ) ∂P)
      atTop (𝓝 0)) :
    ∃ I : Ω → ℝ, AEMeasurable I P ∧ (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) ≠ ∞ ∧
      Tendsto (fun j => ∫⁻ ω, ‖X j ω - I ω‖ₑ ^ (2:ℝ) ∂P) atTop (𝓝 0) := by
  have hL (n : ℕ) : MemLp (X n) 2 P := by
    change eLpNorm (X n) 2 P < ∞
    rw [eLpNorm_two_formula (hm n)]
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hf n))
  let Y := fun n => (hL n).toLp (X n)
  have hcy : CauchySeq Y := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have h := eLpNorm_two_tendsto (Y := fun j : ℕ × ℕ => X j.1 - X j.2)
      (fun j => (hm j.1).sub (hm j.2)) hc
    exact h.congr (fun j => eLpNorm_congr_ae
      (((hL j.1).coeFn_toLp.sub (hL j.2).coeFn_toLp).symm))
  obtain ⟨I, hi⟩ := cauchySeq_tendsto_of_complete hcy
  have hI := Lp.memLp I
  refine ⟨I, hI.aemeasurable, ?_, ?_⟩
  · rw [← square_eLpNorm_two hI.aemeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI.eLpNorm_lt_top.ne
  · have hl : Tendsto (fun j => eLpNorm (X j - ⇑I) 2 P) atTop (𝓝 0) := by
      rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hL I hI, Lp.toLp_coeFn]
      exact hi
    have hs := hl.ennrpow_const 2
    simp_rw [square_eLpNorm_two ((hm _).sub hI.aemeasurable), Pi.sub_apply,
      ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)] at hs
    exact hs

/-- Convergence in mean square implies convergence in measure. -/
theorem measure_of_square_limit {I : Ω → ℝ} (hm : ∀ n, AEMeasurable (X n) P)
    (hI : AEMeasurable I P)
    (hs : Tendsto (fun j => ∫⁻ ω, ‖X j ω - I ω‖ₑ ^ (2:ℝ) ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop I :=
  tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
    (eLpNorm_two_tendsto (Y := fun j => X j - I) (fun j => (hm j).sub hI) hs)

end LevyIntegration
