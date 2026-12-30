module

public import LevyIntegration.Color.Distance

@[expose] public section

/-! # Completion in probability for the pathwise L² norm -/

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

theorem cap_limit_unique (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (hf : ∀ n, ξ.Predictable (F n))
    (hl : Tendsto (fun n => capEnergy (F n-H) P) atTop (𝓝 0))
    (hr : Tendsto (fun n => capEnergy (F n-G) P) atTop (𝓝 0)) :
    H =ᵐ[(base d).prod P] G := by
  have ht := ENNReal.Tendsto.const_mul (a := 2) (hl.add hr) (.inr (by norm_num))
  rw [zero_add,mul_zero] at ht
  refine cap_zero_ae hp hg (nonpos_iff_eq_zero.mp (ge_of_tendsto' ht (fun n => ?_)))
  simpa only [cap_sub_comm H (F n)] using cap_sub_triangle H G hg (hf n)

theorem cap_limit_finite (hp : ξ.Predictable H) (hf : ∀ n, ξ.Predictable (F n))
    (he : ∀ n, ∀ᵐ ω ∂P, pathEnergy (F n) ω ≠ ∞)
    (ht : Tendsto (fun n => capEnergy (F n-H) P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞ := by
  have hb (n : ℕ) : P {ω | pathEnergy H ω = ∞} ≤ capEnergy (F n-H) P := by
    rw [cap_sub_comm]
    have hm := measurable_const (a := (1:ℝ≥0∞)) |>.min (measurable_pathEnergy (hp.sub (hf n)))
    have h := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable 1
    rw [one_mul] at h
    refine le_trans (measure_mono_ae ?_) h
    filter_upwards [he n] with ω hω hh
    change 1 ≤ min 1 (pathEnergy (H-F n) ω)
    suffices hh' : pathEnergy (H-F n) ω = ∞ by rw [hh',min_eq_left le_top]
    by_contra hne
    exact (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨hne,hω⟩)) (pathEnergy_triangle H (F n) (hf n) ω)) hh
  simpa only [ae_iff,ne_eq,not_not] using nonpos_iff_eq_zero.mp (ge_of_tendsto' ht hb)

theorem cap_complete (hf : ∀ n, ξ.Predictable (F n))
    (hc : Tendsto (fun ij : ℕ × ℕ => capEnergy (F ij.1 - F ij.2) P) atTop (𝓝 0)) :
    ∃ G, ξ.Predictable G ∧ Tendsto (fun n => capEnergy (F n-G) P) atTop (𝓝 0) := by
  obtain ⟨φ,G,hφ,hg,hl⟩ := pointwise_subsequence hf hc
  refine ⟨G,hg,ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨⟨k,l⟩,h⟩ := eventually_atTop.mp (hc.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop k] with n hn
  refine le_trans (cap_fatou (H := F n-G) (fun m => (hf n).sub (hf (φ m))) ?_)
    (liminf_le_of_frequently_le ?_)
  · filter_upwards [hl] with ω hω
    filter_upwards [hω] with y hy
    exact tendsto_const_nhds.sub hy
  · exact (hφ.tendsto_atTop.eventually (eventually_ge_atTop l)).frequently.mono fun m hm =>
      h (n,φ m) ⟨hn,hm⟩

theorem capEnergy_complete (hf : ∀ n, ξ.Predictable (F n))
    (he : ∀ n, ∀ᵐ ω ∂P, pathEnergy (F n) ω ≠ ∞)
    (hc : Tendsto (fun ij : ℕ × ℕ => capEnergy (F ij.1 - F ij.2) P) atTop (𝓝 0)) :
    ∃ G, ξ.Predictable G ∧ (∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞) ∧
      Tendsto (fun n => capEnergy (F n-G) P) atTop (𝓝 0) := by
  obtain ⟨G,hg,hl⟩ := cap_complete hf hc
  exact ⟨G,hg,cap_limit_finite hg hf he hl,hl⟩

end GaussianWhite
end LevyIntegration.Noise
