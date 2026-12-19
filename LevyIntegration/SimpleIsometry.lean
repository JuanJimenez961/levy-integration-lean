module

public import LevyIntegration.EventIsometry
public import LevyIntegration.Scalar

@[expose] public section

/-!
# Isometry on a finite window for simple predictable integrands

The fibers of a simple integrand are disjoint predictable events.
Their compensated counts are orthogonal by the event isometry.
-/

open MeasureTheory Set MeasurableSpace
open scoped ENNReal NNReal
noncomputable section

namespace LevyIntegration.Noise

private theorem integral_finite_range {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ univ ≠ ∞) {g : X → ℝ} (hg : Measurable g)
    (s : Finset ℝ) (hs : ∀ x, g x ∈ s) (w : ℝ → ℝ) :
    Integrable (fun x => w (g x)) μ ∧
      (∫ x, w (g x) ∂μ) = ∑ r ∈ s, w r * μ.real (g ⁻¹' {r}) := by
  let _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
  let Xr (r : ℝ) := (g ⁻¹' {r}).indicator (fun _ => w r)
  have he : (fun x => w (g x)) = fun x => ∑ r ∈ s, Xr r x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (g x) (hs x)]
    · simp [Xr]
    · intro r _ hr
      exact indicator_of_notMem (show x ∉ g ⁻¹' {r} from Ne.symm hr) _
  have hi (r : ℝ) (_ : r ∈ s) : Integrable (Xr r) μ :=
    (integrable_const _).indicator (hg (measurableSet_singleton r))
  rw [he]
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro r _
  unfold Xr
  rw [integral_indicator_const _ (hg (measurableSet_singleton r)), smul_eq_mul, mul_comm]

private theorem lintegral_sq_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hi : Integrable (fun x => g x ^ 2) μ) :
    (∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂μ) = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro x
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {W : Set (Mark d)}

/-- Only the diagonal terms in the second moment of the sum survive. -/
private theorem diagonal_sum (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (g : Ω × Mark d → ℝ) (hg : Measurable[generateFrom ξ.rectangles] g) (s : Finset ℝ) :
    let R := fun ω => ∑ r ∈ s, r * ξ.compensatedEvent W (g ⁻¹' {r}) ω
    MemLp R 2 P ∧ (∫ ω, R ω ^ 2 ∂P) =
      ∑ r ∈ s, r ^ 2 * (P.prod (ξ.intensity.restrict W)).real (g ⁻¹' {r}) := by
  let Y (r : ℝ) (ω : Ω) := r * ξ.compensatedEvent W (g ⁻¹' {r}) ω
  let R (ω : Ω) := ∑ r ∈ s, Y r ω
  have hm (r : ℝ) := hg (measurableSet_singleton r)
  have hY (r : ℝ) : MemLp (Y r) 2 P :=
    (ξ.memLp_compensatedEvent hW hp hf (hm r)).const_mul r
  have hR : MemLp R 2 P := memLp_finsetSum s (fun r _ => hY r)
  have hprod (r t : ℝ) : (∫ ω, Y r ω * Y t ω ∂P) =
      (r * t) * (P.prod (ξ.intensity.restrict W)).real ((g ⁻¹' {r}) ∩ (g ⁻¹' {t})) := by
    unfold Y
    simp_rw [mul_mul_mul_comm r _ t]
    rw [integral_const_mul, ξ.event_isometry hW hp hf (hm r) (hm t)]
    rfl
  have hterm (r : ℝ) (hr : r ∈ s) : (∫ ω, Y r ω * R ω ∂P) =
      r ^ 2 * (P.prod (ξ.intensity.restrict W)).real (g ⁻¹' {r}) := by
    unfold R
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum s (f := fun t ω => Y r ω * Y t ω)
      (fun t _ => (hY r).integrable_mul (hY t)), Finset.sum_eq_single_of_mem r hr]
    · rw [hprod, inter_self, sq]
    · intro t _ htr
      have he : (g ⁻¹' {r}) ∩ (g ⁻¹' {t}) = ∅ := by
        ext z
        simp
        exact fun hz => hz.symm ▸ Ne.symm htr
      rw [hprod, he, measureReal_empty, mul_zero]
  refine ⟨hR, ?_⟩
  change (∫ ω, R ω ^ 2 ∂P) = _
  have he (ω : Ω) : R ω ^ 2 = ∑ r ∈ s, Y r ω * R ω := by
    rw [sq, ← Finset.sum_mul]
  simp_rw [he]
  rw [integral_finsetSum s (f := fun r ω => Y r ω * R ω)
    (fun r _ => (hY r).integrable_mul hR)]
  exact Finset.sum_congr rfl hterm

private theorem simple_data {X : Type*} [MeasurableSpace X] (f : SimpleFunc X ℝ) :
    Measurable (f : X → ℝ) ∧ ∃ s : Finset ℝ, ∀ x, f x ∈ s :=
  ⟨f.measurable, f.range, f.mem_range_self⟩

/-- Isometry for the centered integral of a simple predictable integrand. -/
theorem simple_isometry_eq (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (f : @SimpleFunc (Ω × Mark d) (generateFrom ξ.rectangles) ℝ) :
    AEMeasurable (fun ω => (∫ a in W, f (ω,a) ∂ξ.N ω) -
      ∫ a in W, f (ω,a) ∂ξ.intensity) P ∧
    (∫⁻ ω, ‖(∫ a in W, f (ω,a) ∂ξ.N ω) -
      ∫ a in W, f (ω,a) ∂ξ.intensity‖ₑ ^ (2:ℝ) ∂P) =
      ∫⁻ ω, ∫⁻ a in W, ‖f (ω,a)‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P := by
  let _ := ξ.isProbability
  let Q := P.prod (ξ.intensity.restrict W)
  obtain ⟨hf0,s,hs⟩ := @simple_data _ (generateFrom ξ.rectangles) f
  let R := fun ω => ∑ r ∈ s, r * ξ.compensatedEvent W (f ⁻¹' {r}) ω
  let I := fun ω => (∫ a in W, f (ω,a) ∂ξ.N ω) - ∫ a in W, f (ω,a) ∂ξ.intensity
  have hm : Measurable (f : Ω × Mark d → ℝ) := hf0.mono ξ.rectangles_le le_rfl
  have hQ : Q univ ≠ ∞ := by
    unfold Q
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ]
    exact hf
  have hi (ω : Ω) (μ : Measure (Mark d)) (hμ : μ W ≠ ∞) :
      (∫ a in W, f (ω,a) ∂μ) =
        ∑ r ∈ s, r * (μ.restrict W).real (Prod.mk ω ⁻¹' (f ⁻¹' {r})) :=
    (integral_finite_range (μ := μ.restrict W) ((Measure.restrict_apply_univ _).trans_ne hμ)
      (hm.comp measurable_prodMk_left) s (fun a => hs (ω,a)) id).2
  have he : I =ᵐ[P] R := by
    filter_upwards [ξ.ae_nat_count hW hp hf] with ω hω
    obtain ⟨k,hk⟩ := hω
    unfold I R
    rw [hi _ _ (hk.trans_ne (ENNReal.natCast_ne_top k)), hi _ _ hf, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  obtain ⟨hR, hd⟩ := ξ.diagonal_sum hW hp hf f hf0 s
  obtain ⟨hiQ,hq⟩ := integral_finite_range hQ hm s hs (fun r => r ^ 2)
  refine ⟨hR.aestronglyMeasurable.aemeasurable.congr he.symm, ?_⟩
  have hs2 : (∫⁻ ω, ‖I ω‖ₑ ^ (2:ℝ) ∂P) = ∫⁻ ω, ‖R ω‖ₑ ^ (2:ℝ) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    rw [hω]
  rw [hs2, lintegral_sq_real hR.integrable_sq, hd,
    ← lintegral_prod (fun x => ‖f x‖ₑ ^ (2:ℝ)) (hm.eNorm.pow_const _).aemeasurable,
    lintegral_sq_real hiQ, hq]

theorem simple_isometry (ξ : Noise d P) (hW : MeasurableSet W)
    (hp : ∀ z ∈ W, 0 < z.1.1) (hf : ξ.intensity W ≠ ∞)
    (f : @SimpleFunc (Ω × Mark d) (generateFrom ξ.rectangles) ℝ) :
    AEMeasurable (fun ω => (∫ a in W, f (ω,a) ∂ξ.N ω) -
      ∫ a in W, f (ω,a) ∂ξ.intensity) P ∧
    (∫⁻ ω, ‖(∫ a in W, f (ω,a) ∂ξ.N ω) -
      ∫ a in W, f (ω,a) ∂ξ.intensity‖ₑ ^ (2:ℝ) ∂P) ≤
      ∫⁻ ω, ∫⁻ a in W, ‖f (ω,a)‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P := by
  obtain ⟨hm,he⟩ := ξ.simple_isometry_eq hW hp hf f
  exact ⟨hm,he.le⟩

end LevyIntegration.Noise
