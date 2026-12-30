module

public import LevyIntegration.Gaussian.MixedAdditive
public import LevyIntegration.Gaussian.Scattering
public import LevyIntegration.SignMean
import all LevyIntegration.SignMean
import all LevyIntegration.Continuity

@[expose] public section

/-! # Gaussian Daniell mean and squared cell increments

The deterministic sign estimate applies without a Gaussian distribution
assumption on the cell values. Linearity and the simple tests suffice.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H S : Field d Ω} {n : ℕ} {D : Set (ST d)}

theorem simple_pathEnergy_ne_top (hs : ξ.SimpleField S) (ω : Ω) : pathEnergy S ω ≠ ∞ := by
  obtain ⟨_,hr,A,hA,hfin,hz⟩ := hs
  let B := hr.toFinset.sup (fun x => ‖x‖ₑ ^ (2:ℝ))
  have hb : B ≠ ∞ := ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr
    fun _ _ => lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hb hfin) ?_
  rw [← lintegral_indicator_const hA B]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    exact Finset.le_sup (f := fun x => ‖x‖ₑ ^ (2:ℝ)) (hr.mem_toFinset.mpr (mem_range_self (y,ω)))
  · simp [energyDensity,hy,hz (y,ω) hy]

theorem pathEnergy_infinite_sub_simple (hs : ξ.SimpleField S) {ω : Ω} (hh : pathEnergy H ω = ∞) :
    pathEnergy (H-S) ω = ∞ := by
  by_contra h
  apply (show pathEnergy H ω ≠ ∞ from ?_) hh
  have hm : Measurable (fun y => energyDensity S (y,ω)) :=
    (hs.1.measurable.comp measurable_prodMk_right).eNorm.pow_const (2:ℝ)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (ENNReal.add_ne_top.mpr ⟨h,simple_pathEnergy_ne_top hs ω⟩)) ?_
  unfold pathEnergy
  rw [← lintegral_add_right _ hm,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono fun y => sq_difference_le (H (y,ω)) (S (y,ω))

private theorem sign_estimate (C : CellPartition D n) (hH : ξ.SimpleField H)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, W.Integral ((Prod.fst ⁻¹' C.cell i).indicator H) (X i))
    (s : Fin n → Bool) :
    AEMeasurable (fun ω => min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ) P ∧
    (∫⁻ ω, min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ ∂P) ≤ W.rule.mean H := by
  let c := fun i => if s i then (1:ℝ) else -1
  have hf := ξ.simpleField_finsetSum Finset.univ
    (fun i _ => (hH.cell (C.meas i)).smul (c i))
  have hi := Integral.finset_sum Finset.univ (fun i => (hX i).smul (c i))
  have he : (fun ω => ∑ i, (if s i then X i ω else -X i ω)) = ∑ i, c i • X i := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, Pi.smul_apply, smul_eq_mul]
    split <;> simp
  rw [← he] at hi
  refine ⟨aemeasurable_const.min hi.memLp.aestronglyMeasurable.aemeasurable.eNorm,?_⟩
  exact le_iSup_of_le _ (le_iSup_of_le hf (le_iSup_of_le (signed_field_dom C s)
    (le_iSup_of_le _ (le_iSup_of_le (show W.rule.value _ _ from hi) le_rfl))))

private theorem cap_squares (x : Fin n → ℝ≥0∞) :
    min 1 (∑ i, x i) ≤ min 1 (∑ i, min 1 (x i)) := by
  by_cases h : ∀ i, x i ≤ 1
  · simp only [fun i => min_eq_right (h i),le_refl]
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine le_min (min_le_left _ _) ((min_le_left _ _).trans ?_)
  have he := Finset.single_le_sum (f := fun j => min 1 (x j))
    (fun _ _ => zero_le) (Finset.mem_univ i)
  rwa [min_eq_left (le_of_not_ge hi)] at he

private theorem sign_cap_bound (X : Fin n → Ω → ℝ) {K : ℝ≥0∞}
    (h : ∀ s : Fin n → Bool,
      AEMeasurable (fun ω => min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ) P ∧
      (∫⁻ ω, min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ ∂P) ≤ K) :
    (∫⁻ ω, min 1 (∑ i, ‖X i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ 100 * K := by
  let m := (Fintype.card (Fin n → Bool) : ℝ≥0∞)
  have hn : m ≠ 0 := by unfold m; exact_mod_cast (Fintype.card_pos (α := Fin n → Bool)).ne'
  have hf : m ≠ ∞ := ENNReal.natCast_ne_top _
  let Y := fun (s : Fin n → Bool) (ω : Ω) =>
    min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ
  calc
    _ ≤ ∫⁻ ω, 100 * (∑ s, Y s ω) / m ∂P :=
      lintegral_mono fun ω => (cap_squares _).trans (random_sign_bound (fun i => X i ω))
    _ = 100 * (∑ s, ∫⁻ ω, Y s ω ∂P) / m := by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hn),
        lintegral_const_mul' _ _ (by norm_num : (100:ℝ≥0∞) ≠ ∞),
        lintegral_finsetSum' _ (fun s _ => (h s).1)]
    _ ≤ 100 * K := by
      apply (ENNReal.div_le_iff hn hf).mpr
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      have h := Finset.sum_le_card_nsmul Finset.univ (fun s => ∫⁻ ω, Y s ω ∂P)
        K (fun s _ => (h s).2)
      simpa only [m, nsmul_eq_mul, Finset.card_univ, mul_comm] using h

theorem cell_mean_le (C : CellPartition D n) (hH : ξ.SimpleField H)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, W.Integral ((Prod.fst ⁻¹' C.cell i).indicator H) (X i)) :
    (∫⁻ ω, min 1 (∑ i, ‖X i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ 100 * W.rule.mean H := by
  exact sign_cap_bound X (sign_estimate C hH X hX)

end LevyIntegration.Noise.GaussianWhite
