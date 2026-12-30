module

public import LevyIntegration.Fubini.Envelope

@[expose] public section

/-! # A common stopping clock for parameterized integrals -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

open GaussianWhite

variable {r : ℝ → ℝ} {σ : ℝ} {K : Field d Ω}

/-- Density for a fixed compensated weight `r`. The two stochastic L²
terms and the L¹ jump term enter separately. Drift is treated pathwise. -/
def fubiniDensity (ξ : Noise d P) (σ : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ‖σ*x‖ₑ ^ (2:ℝ) + (∫⁻ z, ‖x * r z‖ₑ ^ (2:ℝ) ∂ξ.ν) +
    ∫⁻ z, ‖x * (z - r z)‖ₑ ∂ξ.ν

theorem measurable_fubiniDensity (ξ : Noise d P) (σ : ℝ) (hr : Measurable r) :
    Measurable (ξ.fubiniDensity σ r) := by
  have := ξ.sigmaFinite
  exact (((measurable_const.mul measurable_id).eNorm.pow_const (2:ℝ)).add
    (((measurable_fst.mul (hr.comp measurable_snd)).eNorm.pow_const (2:ℝ)).lintegral_prod_right')).add
      (measurable_fst.mul (measurable_snd.sub (hr.comp measurable_snd))).eNorm.lintegral_prod_right'

@[simp] theorem fubiniDensity_zero (ξ : Noise d P) (σ : ℝ) (r : ℝ → ℝ) :
    ξ.fubiniDensity σ r 0 = 0 := by simp [fubiniDensity]

theorem fubiniDensity_moments (hk : ξ.Predictable K) (hr : Measurable r)
    (hf : (∫⁻ ω, ∫⁻ y, ξ.fubiniDensity σ r (K (y,ω)) ∂base d ∂P) ≠ ∞) :
    MemLp (σ • K) 2 ((base d).prod P) ∧
    MemLp (uncurry (markWith r K)) 2 (P.prod ξ.intensity) ∧
    Integrable (uncurry (markWith (id-r) K)) (P.prod ξ.intensity) := by
  have := ξ.isProbability
  have := ξ.sigmaFinite
  have hs := hk.markWith hr
  have hl := hk.markWith (measurable_id.sub hr)
  refine ⟨(fieldEnergy_ne_top_iff (hk.smul σ).measurable).mp ?_,?_,
    hl.first_iff.mpr ?_⟩
  · exact ne_top_of_le_ne_top hf (lintegral_mono fun _ =>
      lintegral_mono fun _ => le_trans le_self_add le_self_add)
  · change eLpNorm (uncurry (markWith r K)) 2 (P.prod ξ.intensity) < ∞
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hs.measurable.aestronglyMeasurable,ENNReal.toReal_ofNat,
      lintegral_prod _ (hs.measurable.eNorm.pow_const (2:ℝ)).aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hf.lt_top
    simp only [uncurry_apply_pair]
    rw [intensity,lintegral_prod _ ((hs.path ω).eNorm.pow_const (2:ℝ)).aemeasurable]
    exact lintegral_mono fun _ => le_trans le_add_self le_self_add
  · refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => ?_)
    rw [intensity,lintegral_prod _ (hl.path ω).eNorm.aemeasurable]
    exact lintegral_mono fun _ => le_add_self

/-- Convert a nonnegative predictable density into a Gaussian stopping
clock. Infinite values of the density are removed only on null sections. -/
theorem density_localization {f : ℝ → ℝ≥0∞}
    (hk : ξ.Predictable K) (hm : Measurable f) (hz : f 0 = 0)
    (hf : ∀ᵐ ω ∂P, (∫⁻ y, f (K (y,ω)) ∂base d) ≠ ∞) :
    ∃ S : ℕ → Set (ST d × Ω), ∃ A : ℕ → Set Ω,
      (∀ n, ξ.PredictableRegion (S n)) ∧ (∀ n, MeasurableSet (A n)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n) ∧
      (∀ n, ∀ ω ∈ A n, ∀ y, (y,ω) ∈ S n) ∧
      ∀ n, (∫⁻ ω, ∫⁻ y, f ((S n).indicator K (y,ω)) ∂base d ∂P) ≠ ∞ := by
  have := ξ.isProbability
  let g := fun x => Real.sqrt (f x).toReal
  let U := g ∘ K
  have hu : ξ.Predictable U := hk.comp (Real.continuous_sqrt.measurable.comp hm.ennreal_toReal)
  have he : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, energyDensity U (y,ω) = f (K (y,ω)) := by
    filter_upwards [hf] with ω hω
    filter_upwards [ae_lt_top (hm.comp (hk.measurable.comp measurable_prodMk_right)) hω]
      with y hy
    change f (K (y,ω)) < ∞ at hy
    simp only [energyDensity,U,g,comp_apply]
    rw [ENNReal.rpow_two,← eNorm_pow,
      Real.sq_sqrt ENNReal.toReal_nonneg,Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hy.ne]
  have hx : ∀ᵐ ω ∂P, pathEnergy U ω ≠ ∞ := by
    filter_upwards [he,hf] with ω h h' using (lintegral_congr_ae h).trans_ne h'
  refine ⟨stopRegion U,fun n => {ω | pathEnergy U ω ≤ n},predictable_stopRegion hu,
    fun _ => measurableSet_le (measurable_pathEnergy hu) measurable_const,energy_cover hx,
    fun _ _ h => mem_stopRegion h,fun n => ?_⟩
  apply ne_top_of_le_ne_top (stopped_square hu n)
  refine lintegral_mono_ae ?_
  filter_upwards [he] with ω hω
  refine lintegral_mono_ae ?_
  filter_upwards [hω] with y hy
  by_cases h : (y,ω) ∈ stopRegion U n
  · simp only [indicator_of_mem h]
    exact hy.ge
  · simp [h,hz]

end LevyIntegration.Noise
