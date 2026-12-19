module

public import LevyIntegration.RealMark
public import LevyIntegration.SimpleIsometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The second moment bound for a centered Poisson integral

Approximate the positive and negative parts from below on an increasing
sequence of finite windows. Compensation gives sample integrability.
Dominated convergence applies to the two integrals defining the centered
sum. Fatou's lemma then passes the simple-function estimate to the limit.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace Filter
open scoped ENNReal NNReal Topology

noncomputable section
namespace LevyIntegration.Noise

private theorem simple_approximation {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    ∃ g : ℕ → SimpleFunc X ℝ, (∀ n x, ‖g n x‖ ≤ ‖f x‖) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let p := fun x => ENNReal.ofReal (f x)
  let q := fun x => ENNReal.ofReal (-f x)
  have hp : Measurable p := hf.ennreal_ofReal
  have hq : Measurable q := hf.neg.ennreal_ofReal
  let g := fun n => (SimpleFunc.eapprox p n).map ENNReal.toReal -
    (SimpleFunc.eapprox q n).map ENNReal.toReal
  refine ⟨g, ?_, ?_⟩
  · intro n x
    have hp' : (SimpleFunc.eapprox p n x).toReal ≤ ‖f x‖ := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg (f x))]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      exact (le_iSup (fun i => SimpleFunc.eapprox p i x) n).trans
        ((SimpleFunc.iSup_eapprox_apply hp x).le.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    have hq' : (SimpleFunc.eapprox q n x).toReal ≤ ‖f x‖ := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg (f x))]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      exact (le_iSup (fun i => SimpleFunc.eapprox q i x) n).trans
        ((SimpleFunc.iSup_eapprox_apply hq x).le.trans
          (ENNReal.ofReal_le_ofReal (neg_le_abs _)))
    simp only [g, sub_apply, SimpleFunc.map_apply]
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans hp',
      (sub_le_self _ ENNReal.toReal_nonneg).trans hq'⟩
  · intro x
    have he : (p x).toReal - (q x).toReal = f x := by
      simp only [p,q,ENNReal.toReal_ofReal']
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [← he]
    exact ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      (SimpleFunc.tendsto_eapprox hp x)).sub
        ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hq x))

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {R : MarkField d Ω}

private theorem measurable_lift (ξ : Noise d P) (hR : ξ.RealPredictable R) :
    Measurable[generateFrom ξ.rectangles] (fun z : Ω × Mark d =>
      R z.1 (((z.2.1.1.toNNReal : ℝ),z.2.1.2),z.2.2)) := by
  have hm : @Measurable (Ω × Mark d) ℝ (generateFrom ξ.rectangles) (borel ℝ)
      (fun z => z.2.2) := by
    intro B hB
    apply measurableSet_generateFrom
    rw [← BorelSpace.measurable_eq] at hB
    refine ⟨0,univ,{z | z.2 ∈ B},MeasurableSet.univ,hB.preimage measurable_snd,
      fun _ _ h => h,?_⟩
    ext q
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  exact hR.predictable.comp ((ξ.time_measurable.prodMk ξ.spatial_measurable).prodMk hm)

private theorem approximation (ξ : Noise d P) (hR : ξ.RealPredictable R) :
    ∃ f : ℕ → @SimpleFunc (Ω × Mark d) (generateFrom ξ.rectangles) ℝ,
      (∀ n ω (a : Mark d), 0 < a.1.1 → ‖f n (ω,a)‖ ≤ ‖R ω a‖) ∧
      ∀ ω (a : Mark d), 0 < a.1.1 → Tendsto (fun n => f n (ω,a)) atTop (𝓝 (R ω a)) := by
  obtain ⟨f,hg,hl⟩ := @simple_approximation _ (generateFrom ξ.rectangles) _ (ξ.measurable_lift hR)
  refine ⟨f, ?_, ?_⟩
  · intro n ω a ha
    simpa only [Real.coe_toNNReal _ ha.le, Prod.mk.eta] using hg n (ω,a)
  · intro ω a ha
    simpa only [Real.coe_toNNReal _ ha.le, Prod.mk.eta] using hl (ω,a)

private def region (ξ : Noise d P) (n : ℕ) : Set (Mark d) :=
  spanningSets ξ.intensity n ∩ {a | 0 < a.1.1}

private theorem region_measurable (ξ : Noise d P) (n : ℕ) : MeasurableSet (ξ.region n) :=
  (measurableSet_spanningSets ξ.intensity n).inter
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))

private theorem region_finite (ξ : Noise d P) (n : ℕ) : ξ.intensity (ξ.region n) ≠ ∞ :=
  ne_top_of_le_ne_top (measure_spanningSets_lt_top ξ.intensity n).ne
    (measure_mono inter_subset_left)

private theorem integrated_approximation (ξ : Noise d P)
    {f : ℕ → @SimpleFunc (Ω × Mark d) (generateFrom ξ.rectangles) ℝ}
    (hg : ∀ n ω (a : Mark d), 0 < a.1.1 → ‖f n (ω,a)‖ ≤ ‖R ω a‖)
    (hl : ∀ ω (a : Mark d), 0 < a.1.1 → Tendsto (fun n => f n (ω,a)) atTop (𝓝 (R ω a)))
    (ω : Ω) (μ : Measure (Mark d)) (hp : ∀ᵐ a ∂μ, 0 < a.1.1) (hi : Integrable (R ω) μ) :
    Tendsto (fun n => ∫ a in ξ.region n, f n (ω,a) ∂μ) atTop (𝓝 (∫ a, R ω a ∂μ)) := by
  let g := fun n => (ξ.region n).indicator fun a => f n (ω,a)
  have hm : ∀ n, Measurable (g n) := fun n =>
    (((@SimpleFunc.measurable _ _ (generateFrom ξ.rectangles) _ (f n)).mono
      ξ.rectangles_le le_rfl).comp
      measurable_prodMk_left).indicator (ξ.region_measurable n)
  have hb : ∀ n, ∀ᵐ a ∂μ, ‖g n a‖ ≤ ‖R ω a‖ := by
    intro n
    filter_upwards with a
    by_cases h : a ∈ ξ.region n
    · rw [show g n a = f n (ω,a) from indicator_of_mem h _]
      exact hg _ _ _ h.2
    · simp only [g, indicator_of_notMem h, norm_zero, norm_nonneg]
  have hl' : ∀ᵐ a ∂μ, Tendsto (fun n => g n a) atTop (𝓝 (R ω a)) := by
    filter_upwards [hp] with a ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show a ∈ ⋃ n, spanningSets ξ.intensity n by
      rw [iUnion_spanningSets]
      exact mem_univ _)
    refine (hl ω a ha).congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (indicator_of_mem (show a ∈ ξ.region n from ⟨spanningSets_mono hn hj,ha⟩)
      (fun b => f n (ω,b))).symm
  have h := tendsto_integral_of_dominated_convergence (fun a => ‖R ω a‖)
    (fun n => (hm n).aestronglyMeasurable) hi.norm hb hl'
  simpa only [g,integral_indicator (ξ.region_measurable _)] using h

private theorem fatou_sq {u : ℕ → Ω → ℝ} {v : Ω → ℝ} {C : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (u n) P) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => u n ω) atTop (𝓝 (v ω)))
    (hb : ∀ n, (∫⁻ ω, ‖u n ω‖ₑ ^ (2 : ℝ) ∂P) ≤ C) :
    (∫⁻ ω, ‖v ω‖ₑ ^ (2 : ℝ) ∂P) ≤ C := by
  let g := fun n ω => ‖u n ω‖ₑ ^ (2 : ℝ)
  have hm' : ∀ n, AEMeasurable (g n) P := fun n => (hm n).eNorm.pow_const _
  calc
    _ = ∫⁻ ω, liminf (fun n => g n ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hl] with ω hω
      exact (hω.eNorm.ennrpow_const 2).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, g n ω ∂P) atTop := lintegral_liminf_le' hm'
    _ ≤ C := liminf_le_of_frequently_le (Eventually.of_forall hb).frequently

/-- Upper second moment bound for a predictable integrable real integrand,
with no restriction on the total intensity of its support. -/
theorem isometry (ξ : Noise d P) : ξ.Isometry := by
  intro R hR hi
  obtain ⟨f,hg,hl⟩ := ξ.approximation hR
  have hs := fun n => ξ.simple_isometry (ξ.region_measurable n)
    (fun _ ha => ha.2) (ξ.region_finite n) (f n)
  refine fatou_sq (fun n => (hs n).1) ?_ ?_
  · have hp : ∀ᵐ a ∂ξ.intensity, 0 < a.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [ξ.positiveTimes, hR.integrable_sample hi, hR.integrable_path hi] with ω hω hN hI
    have hp' : ∀ᵐ a ∂ξ.N ω, 0 < a.1.1 := by
      rw [ae_iff]
      simpa only [not_lt] using hω
    exact (ξ.integrated_approximation hg hl ω _ hp' hN).sub
      (ξ.integrated_approximation hg hl ω _ hp hI)
  · intro n
    refine (hs n).2.trans (lintegral_mono fun ω => ?_)
    refine le_trans ?_ (setLIntegral_le_lintegral (ξ.region n) _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (ξ.region_measurable n)] with a ha
    exact ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr (hg n ω a ha.2)) (by norm_num)

end LevyIntegration.Noise
