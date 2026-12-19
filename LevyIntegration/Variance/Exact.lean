module

public import LevyIntegration.CompensatedL2
import all LevyIntegration.Isometry
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

/-!
# The exact isometry for square-integrable marks

On a set of finite intensity the isometry is known for simple predictable
fields. Restrict a scalar approximation of the integrand to such a set.
The error goes to zero in mean square, both for the marks and for the
integrals, so their limiting second moments agree.
-/

open MeasureTheory Set MeasurableSpace Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {I : Ω → ℝ}

/-- A finite-range function of the integrand on a deterministic window. -/
private def slice (R : MarkField d Ω) (W : Set (Mark d))
    (f : SimpleFunc ℝ ℝ) : MarkField d Ω := fun ω => W.indicator (fun a => f (R ω a))

private theorem slice_predictable (hp : ξ.RealPredictable R) {W : Set (Mark d)}
    (hW : MeasurableSet W) (f : SimpleFunc ℝ ℝ) :
    ξ.RealPredictable (slice R W f) := by
  have h := hp.realtest f.measurable
  refine ⟨h.measurable.indicator (hW.preimage measurable_snd), ?_⟩
  have hpred := h.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)]
    at hpred ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  exact hpred.indicator
    (hW.preimage (((ht.prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd))

private theorem slice_first (ξ : Noise d P) (R : MarkField d Ω) {W : Set (Mark d)}
    (hW : MeasurableSet W) (hf : ξ.intensity W ≠ ∞) (f : SimpleFunc ℝ ℝ) :
    (∫⁻ ω, ∫⁻ a, ‖slice R W f ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  let C := f.range.sup (fun v => ‖v‖ₑ)
  have hc : C ≠ ∞ := (Finset.sup_lt_iff bot_lt_top |>.mpr
    fun v (_ : v ∈ f.range) => eNorm_lt_top (x := v)).ne
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hf)
  rw [← lintegral_indicator_const hW C]
  conv_rhs => rw [← mul_one (∫⁻ a, _ ∂ξ.intensity), ← measure_univ (μ := P), ← lintegral_const]
  apply lintegral_mono
  intro ω
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ W
  · simp only [slice, indicator_of_mem ha]
    exact Finset.le_sup (f := fun v => ‖v‖ₑ) (f.mem_range_self _)
  · simp [slice, ha]

private theorem slice_isometry (hp : ξ.RealPredictable R) {W : Set (Mark d)}
    (hW : MeasurableSet W) (hs : ∀ a ∈ W, 0 < a.1.1) (hf : ξ.intensity W ≠ ∞)
    (f : SimpleFunc ℝ ℝ) :
    (∫⁻ ω, ‖ξ.centered (slice R W f) ω‖ₑ ^ (2:ℝ) ∂P) =
    ∫⁻ ω, ∫⁻ a, ‖slice R W f ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P := by
  let g := @SimpleFunc.comp _ _ _ (generateFrom ξ.rectangles) _ f _ (ξ.measurable_lift hp)
  have he (ω : Ω) (a : Mark d) (ha : a ∈ W) : g (ω,a) = f (R ω a) := by
    change f (R ω (((a.1.1.toNNReal : ℝ),a.1.2),a.2)) = _
    rw [Real.coe_toNNReal _ (hs _ ha).le]
  have hi (ω : Ω) (μ : Measure (Mark d)) :
      (∫ a, slice R W f ω a ∂μ) = ∫ a in W, g (ω,a) ∂μ := by
    unfold slice
    rw [integral_indicator hW]
    apply setIntegral_congr_fun hW
    exact fun a ha => (he ω a ha).symm
  unfold centered
  simp_rw [hi]
  rw [(ξ.simple_isometry_eq hW hs hf g).2]
  apply lintegral_congr
  intro ω
  rw [← lintegral_indicator hW]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ W
  · simp only [slice, indicator_of_mem ha, he ω a ha]
  · simp [slice, ha]

private theorem approx_marks (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    ∃ F : ℕ → MarkField d Ω,
      (∀ n, ξ.RealPredictable (F n)) ∧
      (∀ n, (∫⁻ ω, ∫⁻ a, ‖F n ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞) ∧
      (∀ n, (∫⁻ ω, ‖ξ.centered (F n) ω‖ₑ ^ (2:ℝ) ∂P) =
        ∫⁻ ω, ∫⁻ a, ‖F n ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ∧
      Tendsto (fun n => ∫⁻ ω, ∫⁻ a, ‖F n ω a - R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P)
        atTop (𝓝 0) := by
  let f := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id univ 0 (mem_univ _)
  let F := fun n => slice R (ξ.region n) (f n)
  have hF (n : ℕ) := slice_predictable hp (ξ.region_measurable n) (f n)
  refine ⟨F, hF, fun n => slice_first ξ R (ξ.region_measurable n) (ξ.region_finite n) (f n),
    fun n => slice_isometry hp (ξ.region_measurable n) (fun _ ha => ha.2)
      (ξ.region_finite n) (f n), ?_⟩
  let D := fun (n : ℕ) (z : Ω × Mark d) => ‖F n z.1 z.2 - R z.1 z.2‖ₑ ^ (2:ℝ)
  let B := fun z : Ω × Mark d => ‖R z.1 z.2‖ₑ ^ (2:ℝ)
  have hD (n : ℕ) : Measurable (D n) :=
    ((hF n).difference hp).measurable.eNorm.pow_const _
  have hb : (∫⁻ z, B z ∂P.prod ξ.intensity) ≠ ∞ := by
    rw [lintegral_prod B (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable]
    exact hf
  have hle (n : ℕ) : D n ≤ᵐ[P.prod ξ.intensity] B := by
    filter_upwards with z
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 2)
    by_cases hz : z.2 ∈ ξ.region n
    · simp only [F, slice, indicator_of_mem hz]
      have h := SimpleFunc.nnNorm_approxOn_le (f := (id : ℝ → ℝ)) measurable_id
        (mem_univ (0:ℝ)) (R z.1 z.2) n
      exact eNorm_le_iff_norm_le.mpr (by simpa only [id_eq,sub_zero,coe_nnNorm] using
        (NNReal.coe_le_coe.mpr h))
    · simp [F, slice, hz]
  have hlim : ∀ᵐ z ∂P.prod ξ.intensity, Tendsto (fun n => D n z) atTop (𝓝 0) := by
    have hpos : ∀ᵐ a ∂ξ.intensity, 0 < a.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpos] with z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ j, spanningSets ξ.intensity j by
      rw [iUnion_spanningSets]
      exact mem_univ _)
    have h : Tendsto (fun j => f j (R z.1 z.2)) atTop (𝓝 (R z.1 z.2)) :=
      SimpleFunc.tendsto_approxOn (f := (id : ℝ → ℝ)) measurable_id
        (mem_univ (0:ℝ)) (x := R z.1 z.2) (by simp)
    have h' : Tendsto (fun j => F j z.1 z.2) atTop (𝓝 (R z.1 z.2)) := by
      apply h.congr'
      filter_upwards [eventually_ge_atTop i] with j hj
      exact (indicator_of_mem (show z.2 ∈ ξ.region j from ⟨spanningSets_mono hj hi,hz⟩)
        (fun a => f j (R z.1 a))).symm
    simpa only [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2 by norm_num)]
      using (h'.sub_const (R z.1 z.2)).eNorm.ennrpow_const (2:ℝ)
  have h := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) B hD hle hb hlim
  simp_rw [lintegral_zero, lintegral_prod _ (hD _).aemeasurable] at h
  exact h

private theorem root_two {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : X → ℝ}
    (hm : AEMeasurable U μ) :
    eLpNorm U 2 μ = (∫⁻ x, ‖U x‖ₑ ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat]

private theorem norm_triang {X : Type*} [MeasurableSpace X] (μ : Measure X) (U V : X → ℝ) :
    eLpNorm U 2 μ ≤ eLpNorm (U - V) 2 μ + eLpNorm V 2 μ := by
  simpa only [sub_add_cancel] using
    eLpNorm_add_le (f := U - V) (g := V) (μ := μ) (by norm_num : (1:ℝ≥0∞) ≤ 2)

private theorem norm_limit_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {U : X → ℝ} {V : Y → ℝ} {F : ℕ → X → ℝ} {G : ℕ → Y → ℝ}
    (hU : Tendsto (fun n => eLpNorm (F n - U) 2 μ) atTop (𝓝 0))
    (hV : Tendsto (fun n => eLpNorm (G n - V) 2 ν) atTop (𝓝 0))
    (he : ∀ n, eLpNorm (F n) 2 μ = eLpNorm (G n) 2 ν) :
    eLpNorm U 2 μ ≤ eLpNorm V 2 ν := by
  have ht := hU.add (hV.add (tendsto_const_nhds (x := eLpNorm V 2 ν)))
  rw [zero_add,zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards with n
  have h := norm_triang μ U (F n)
  rw [eLpNorm_sub_comm, he] at h
  exact h.trans (add_le_add le_rfl (norm_triang ν (G n) V))

private theorem sq_limit_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : X → ℝ} {F : ℕ → X → ℝ}
    (hu : AEMeasurable U μ) (hm : ∀ n, AEMeasurable (F n) μ)
    (hc : Tendsto (fun n => ∫⁻ x, ‖F n x - U x‖ₑ ^ (2:ℝ) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n - U) 2 μ) atTop (𝓝 0) := by
  simp_rw [root_two ((hm _).sub hu), Pi.sub_apply]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using hc.ennrpow_const (1/2)

/-- The compensated integral of a predictable square-integrable mark
has second moment exactly equal to its expected integrated square. -/
theorem CompensatedL2.energy_eq (hi : ξ.CompensatedL2 R I) (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) = ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P := by
  obtain ⟨F,hF,h1,h2,hlim⟩ := approx_marks hp hf
  let Y := fun n => ξ.centered (F n)
  let X := fun n => Function.uncurry (F n)
  let Q := P.prod ξ.intensity
  have hm (n : ℕ) : AEMeasurable (Y n) P := ξ.centered_aemeasurable (hF n) (h1 n)
  have hX (n : ℕ) : AEMeasurable (X n) Q := (hF n).measurable.aemeasurable
  have hR : AEMeasurable (Function.uncurry R) Q := hp.measurable.aemeasurable
  have hlY := sq_limit_norm hi.1 hm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      (fun n => hi.2.2 (hF n) (h1 n)))
  have hlX : Tendsto (fun n => eLpNorm (X n - Function.uncurry R) 2 Q) atTop (𝓝 0) := by
    apply sq_limit_norm hR hX
    refine hlim.congr fun n => ?_
    exact (lintegral_prod _ (((hF n).difference hp).measurable.eNorm.pow_const (2:ℝ)).aemeasurable).symm
  have hYX (n : ℕ) : eLpNorm (Y n) 2 P = eLpNorm (X n) 2 Q := by
    rw [root_two (hm n), root_two (hX n)]
    exact congrArg (fun r : ℝ≥0∞ => r ^ (1/2:ℝ))
      ((h2 n).trans (lintegral_prod _ ((hF n).measurable.eNorm.pow_const (2:ℝ)).aemeasurable).symm)
  have h := le_antisymm (norm_limit_le hlY hlX hYX)
    (norm_limit_le hlX hlY (fun n => (hYX n).symm))
  have he := congrArg (fun v : ℝ≥0∞ => v ^ (2:ℝ)) h
  simp only [root_two hi.1, root_two hR, ← ENNReal.rpow_mul,
    show (1/2:ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at he
  exact he.trans (lintegral_prod _ (hp.measurable.eNorm.pow_const (2:ℝ)).aemeasurable)

end LevyIntegration.Noise
