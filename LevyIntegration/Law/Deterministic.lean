module

public import LevyIntegration.Law.JumpExponent
public import LevyIntegration.Algebra.Deterministic

@[expose] public section

/-!
# Characteristic function for a deterministic predictable field

The marked integrand is cut off where the absolute transformed mark is
small. The Poisson exponential formula applies at each cutoff. Dominated
convergence removes the cutoff from the deterministic exponent, while
convergence in probability identifies the random variable on the left.
-/

open MeasureTheory Filter Set Complex
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

namespace Noise

variable (ξ : Noise d P)

private theorem phase_window' {W : Set (ST d × ℝ)}
    (hm : MeasurableSet W) (hf : ξ.intensity W ≠ ∞)
    {f : ST d × ℝ → ℝ} (h : Measurable f) (hi : ∀ᵐ ω ∂P, IntegrableOn f W (ξ.N ω))
    (u : ℝ) :
    (∫ ω, phase u (∫ z in W, f z ∂ξ.N ω) ∂P) =
      exp (∫ z in W, phase u (f z) - 1 ∂ξ.intensity) := by
  let W' := W ∩ {z | 0 < z.1.1}
  have hm' : MeasurableSet W' := hm.inter (measurableSet_lt measurable_const measurable_fst.fst)
  have he : W =ᵐ[ξ.intensity] W' := by
    have hp : ∀ᵐ a ∂ξ.intensity, 0 < a.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [hp] with z hz
    simp [W',hz]
  rw [setIntegral_congr_set he, ← ξ.phase_window hm' (fun _ h => h.2)
    (ne_top_of_le_ne_top hf (measure_mono inter_subset_left)) h
    (hi.mono fun _ h => h.mono_set inter_subset_left) u]
  apply integral_congr_ae
  filter_upwards [ξ.positiveTimes] with ω hω
  congr 1
  apply setIntegral_congr_set
  have hp : ∀ᵐ z ∂ξ.N ω, 0 < z.1.1 := by rw [ae_iff]; simpa only [not_lt] using hω
  filter_upwards [hp] with z hz
  simp [W',hz]

private theorem phase_centered_window {W : Set (ST d × ℝ)}
    (hm : MeasurableSet W) (hf : ξ.intensity W ≠ ∞)
    {f : ST d × ℝ → ℝ} (h : Measurable f) (hi : ∀ᵐ ω ∂P, IntegrableOn f W (ξ.N ω))
    (u c : ℝ) :
    (∫ ω, phase u (c + (∫ z in W, f z ∂ξ.N ω) - ∫ z in W, χ (f z) ∂ξ.intensity) ∂P) =
      exp (↑(c*u) * I + ∫ z in W, jumpTerm u (f z) ∂ξ.intensity) := by
  let μ := ξ.intensity.restrict W
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ; rwa [Measure.restrict_apply_univ,lt_top_iff_ne_top]⟩
  have hχ : Integrable (fun z => χ (f z)) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (measurable_χ.comp h).aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_χ_le_one _
  have hφ : Integrable (fun z => phase u (f z) - 1) μ := by
    apply (integrable_const (μ := μ) (2:ℝ)).mono'
      (((phase_continuous u).measurable.comp h).sub measurable_const).aestronglyMeasurable
    refine ae_of_all _ fun z => (norm_sub_le _ _).trans ?_
    norm_num
  have he : (∫ z in W, jumpTerm u (f z) ∂ξ.intensity) =
      (∫ z in W, phase u (f z) - 1 ∂ξ.intensity) - ↑((∫ z in W, χ (f z) ∂ξ.intensity)*u) * I := by
    dsimp only [μ] at hφ hχ
    unfold jumpTerm
    have ha : Integrable (fun z => (↑(χ (f z) * u) : ℂ) * I) (ξ.intensity.restrict W) :=
      (hχ.mul_const u).ofReal.mul_const I
    rw [integral_sub hφ ha, integral_mul_const,
      integral_complex_ofReal, integral_mul_const]
  simp only [phase_sub,phase_add]
  rw [integral_mul_const,integral_const_mul,ξ.phase_window' hm hf h hi,he]
  unfold phase
  rw [←exp_add, ←exp_add]
  congr 1
  ring

variable {ξ} {f : ST d → ℝ} {Y : Ω → ℝ}

/-- Characteristic function of the integral of a deterministic field,
including arbitrary drift and asymmetric jumps. -/
theorem IsIntegral.phase_deterministic (hi : ξ.IsIntegral (deterministic f) Y)
    (hf : Measurable f) (u : ℝ) :
    (∫ ω, phase u (Y ω) ∂P) =
      exp (↑((∫ s, ξ.drift (f s) ∂base d)*u) * I +
        ∫ z, jumpTerm u (f z.1 * z.2) ∂ξ.intensity) := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  let g := fun z : ST d × ℝ => f z.1 * z.2
  have hg : Measurable g := (hf.comp measurable_fst).mul measurable_snd
  have hp := ξ.deterministic_predictable hf
  have hfin : (∫⁻ z, (min 1 ‖g z‖ₑ) ^ (2:ℝ) ∂ξ.intensity) ≠ ∞ := by
    obtain ⟨ω,hω⟩ := hi.1.exists
    rw [intensity, lintegral_prod _ ((measurable_const.min hg.eNorm).pow_const _).aemeasurable]
    exact ne_top_of_le_ne_top hω <| lintegral_mono fun _ => le_add_self
  have he (n : ℕ) : (∫ ω, phase u (ξ.approx (deterministic f) n ω) ∂P) =
      exp (↑((∫ s, ξ.drift (f s) ∂base d)*u) * I +
        ∫ z in activeMarks g n, jumpTerm u (g z) ∂ξ.intensity) := by
    have hm := activeMarks_measurable hg n
    have hab : (fun z => above n (g z)) = (activeMarks g n).indicator g := by
      funext z; simp [activeMarks, above, indicator]
    have hχ : (fun z => χ (above n (g z))) = (activeMarks g n).indicator (χ ∘ g) := by
      funext z
      by_cases hz : z ∈ activeMarks g n
      · rw [show above n (g z) = _ from congrFun hab z, indicator_of_mem hz, indicator_of_mem hz]
        rfl
      · rw [show above n (g z) = _ from congrFun hab z, indicator_of_notMem hz,
          indicator_of_notMem hz]; simp [χ]
    have ha : ∀ᵐ ω ∂P, IntegrableOn g (activeMarks g n) (ξ.N ω) := by
      filter_upwards [hp.finite hi.1] with ω hω
      rw [← integrable_indicator_iff hm, ← hab]
      exact (hω.2 n).1
    rw [← ξ.phase_centered_window hm (activeMarks_finite hg hfin n) hg ha]
    apply integral_congr_ae
    filter_upwards with ω
    change phase u ((∫ s, ξ.drift (f s) ∂base d) +
      (∫ z, above n (g z) ∂ξ.N ω) - (∫ z, χ (above n (g z)) ∂ξ.intensity)) = _
    rw [hχ,hab,integral_indicator hm,integral_indicator hm]
    rfl
  obtain ⟨v,hv,hv'⟩ := hi.2.exists_seq_tendsto_ae
  have hl := phase_limit (X := fun n => ξ.approx (deterministic f) (v n))
    (fun n => approx_meas hp hi.1 (v n)) hv' u
  refine tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n => he (v n))) ?_
  exact (continuous_exp.tendsto _).comp
    (tendsto_const_nhds.add ((jumpTerm_limit hg hfin u).comp hv.tendsto_atTop))

end Noise
end LevyIntegration
