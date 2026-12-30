module

public import LevyIntegration.Marked.Paths
public import LevyIntegration.Quadratic.Cutoff

@[expose] public section

/-! # Quadratic sums for a truncated mark and its finite variation compensator -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

def markVariation (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω) :=
  cumulative markTime (ξ.N ω) (fun a => R ω a ^ 2)

def jumpApprox (ξ : Noise d P) (R : MarkField d Ω) (j : ℕ) :=
  ξ.largeProcess R + ξ.markCutoff (clipped R) j

theorem RealPredictable.variation_measurable (hr : ξ.RealPredictable R)
    (hi : ∀ᵐ ω ∂P, Integrable (fun a => R ω a ^ 2) (ξ.N ω)) (t : ℝ) :
    AEMeasurable (fun ω => ξ.markVariation R ω t) P := by
  have hp := hr.realtest (f := fun x => x^2) (by fun_prop)
  have hu := (hp.markUpTo t.toNNReal).sample_meas (hi.mono fun _ h =>
    h.indicator (measurable_markTime measurableSet_Ioc))
  simpa only [Noise.markUpTo,integral_indicator (measurable_markTime measurableSet_Ioc),
    timeInterval_toNNReal,markVariation,cumulative] using hu

theorem RealPredictable.variation_uniform (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) (T : ℝ) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun j => ξ.markVariation (retain R j) ω)
      (ξ.markVariation R ω) atTop (Icc 0 T) := by
  filter_upwards [hr.sample_square hf] with ω hi
  refine primitive_uniform (S := fun t => markTime ⁻¹' Ioc 0 t)
    (fun _ ht => preimage_mono (Ioc_subset_Ioc le_rfl ht.2)) hi.integrableOn
    (fun j => (retained_square (hr.path ω) hi j).integrableOn.aestronglyMeasurable) ?_ ?_
  · intro j a
    simp only [retain,above]
    split <;> simp [sq_nonneg]
  · intro a
    exact tendsto_const_nhds.congr' ((eventually_above (R ω a)).mono fun _ h =>
      (congrArg (· ^ 2) h).symm)

omit m in
theorem retain_clipped (R : MarkField d Ω) (j : ℕ) :
    retain R 0 + retain (clipped R) j = retain R j := by
  funext ω a
  by_cases h : |R ω a| ≤ 1
  · simp [retain,above,clipped,χ,h,not_lt_of_ge h]
  have hu : 1 / ((j:ℝ) + 1) < |R ω a| :=
    lt_of_le_of_lt (by rw [div_le_iff₀ (by positivity)]; simp) (lt_of_not_ge h)
  simp [retain,above,clipped,χ,h,show ((j:ℝ) + 1)⁻¹ < |R ω a| by simpa using hu,lt_of_not_ge h]

theorem jumpApprox_eq (ξ : Noise d P) (R : MarkField d Ω) (j : ℕ) (ω : Ω)
    (hi : Integrable (retain R 0 ω) (ξ.N ω))
    (hj : Integrable (retain (clipped R) j ω) (ξ.N ω)) :
    realPath (ξ.jumpApprox R j) ω =
      (0 - cumulative markTime ξ.intensity (retain (clipped R) j ω)) +
        cumulative markTime (ξ.N ω) (retain R j ω) := by
  funext t
  simp only [realPath,jumpApprox,largeProcess,largeSum_upTo,rawPath,markCutoff,centered,
    markUpTo,integral_indicator (measurable_markTime measurableSet_Ioc),timeInterval_toNNReal,
    Pi.add_apply,Pi.sub_apply,Pi.zero_apply,cumulative]
  rw [← retain_clipped R j,Pi.add_apply,integral_add' hi.integrableOn hj.integrableOn]
  ring

theorem RealPredictable.clipped_second (ξ : Noise d P) (R : MarkField d Ω)
    (hf : (∫⁻ ω, ξ.markMass cutSquare R ω ∂P) ≠ ∞) :
    (∫⁻ ω, ξ.markMass markSquare (Noise.clipped R) ω ∂P) ≠ ∞ :=
  ne_top_of_le_ne_top hf (lintegral_mono fun _ => lintegral_mono fun _ => chi_square_le _)

theorem RealPredictable.approx_prefix (hr : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ξ.markMass cutSquare R ω ∂P) ≠ ∞) (j : ℕ) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ (Z A : ℝ → ℝ) (k : ℕ → ℕ), StrictMono k → ContinuousOn Z (Icc 0 T) →
      Tendsto (prefixError T Z A ∘ k) atTop (𝓝 0) →
      Tendsto (prefixError T (Z + realPath (ξ.jumpApprox R j) ω)
        (A + ξ.markVariation (retain R j) ω) ∘ k) atTop (𝓝 0) := by
  have hu := (ae_lt_top (hr.markMass cutSquare_meas) hf).mono fun _ h => h.ne
  have h1 := retain_first_finite (by norm_num : (1:ℝ) ≤ 2) j (clipped_second ξ R hf)
  filter_upwards [hr.retained_integrable hu,hr.sample_square hu,ξ.ae_simpleSample,
    (hr.clipped.truncate j).integrable_path h1,(hr.clipped.truncate j).integrable_sample h1]
    with ω hi hsq hs hp hq
  intro Z A k hk hc hz
  let V := cumulative markTime ξ.intensity (retain (Noise.clipped R) j ω)
  let U := cumulative markTime (ξ.N ω) (retain R j ω)
  have hv : GridBV T V := cumulative_gridBV measurable_markTime hp hT
  have hb : GridBV T U := cumulative_gridBV measurable_markTime (hi j) hT
  have cv : Continuous V := cumulative_continuous measurable_markTime hp ξ.intensity_time_null
  have h0 : GridBV T 0 := ⟨1,by simp [delta]⟩
  have hh : Continuous (0 - V) := continuous_const.sub cv
  have ha := (h0.sub hv).prefix_zero hT hh.continuousOn hk
  have h1 := prefixError_add hT hk hc (h0.sub hv) hz ha
  rw [add_zero] at h1
  have h2 : Tendsto (prefixError T U (ξ.markVariation (retain R j) ω) ∘ k) atTop (𝓝 0) :=
    (prefixError_atomic hs ((hr.truncate j).path ω) (hi j)
      (retained_square (hr.path ω) hsq j) hT).comp hk.tendsto_atTop
  rw [jumpApprox_eq ξ R j ω (hi 0) hq,← add_assoc]
  exact prefixError_add hT hk (hc.add hh.continuousOn) hb h1 h2

end LevyIntegration.Noise
