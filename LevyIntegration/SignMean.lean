module

public import LevyIntegration.CellSimple
public import LevyIntegration.CellPartition
public import LevyIntegration.Extension
public import LevyIntegration.Rademacher

@[expose] public section

/-!
# Capped squares of integrals on a finite partition

For every fixed choice of signs the resulting simple field is dominated
by the original field. Averaging these integrals over the signs bounds
the sum of the capped squares in terms of the Daniell mean.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω} {n : ℕ} {D : Set (ST d)}

omit [MeasurableSpace Ω] in
private theorem signed_field_dom (C : CellPartition D n) (s : Fin n → Bool)
    (z : ST d × Ω) :
    |(∑ i, (if s i then (1:ℝ) else -1) • (Prod.fst ⁻¹' C.cell i).indicator H) z|
      ≤ |H z| := by
  rw [Finset.sum_apply]
  by_cases hz : z.1 ∈ D
  · obtain ⟨i,hi⟩ := C.cover z.1 hz
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [Pi.smul_apply, smul_eq_mul, indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' C.cell i from hi)]
      split <;> simp
    · intro j _ hji
      have hn : z ∉ Prod.fst ⁻¹' C.cell j :=
        Set.disjoint_left.mp (C.disj hji.symm) hi
      rw [Pi.smul_apply, indicator_of_notMem hn, smul_zero]
  · rw [Finset.sum_eq_zero]
    · simp
    · intro i _
      have hn : z ∉ Prod.fst ⁻¹' C.cell i := fun h => hz (C.sub i h)
      rw [Pi.smul_apply, indicator_of_notMem hn, smul_zero]

private theorem signed_mean (C : CellPartition D n) (hH : ξ.SimpleField H)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, ξ.IsIntegral ((Prod.fst ⁻¹' C.cell i).indicator H) (X i))
    (s : Fin n → Bool) :
    AEMeasurable (fun ω => min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ) P ∧
    (∫⁻ ω, min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ ∂P) ≤ ξ.daniellMean H := by
  let c := fun i => if s i then (1:ℝ) else -1
  let U := fun i => (Prod.fst ⁻¹' C.cell i).indicator H
  have hU (i : Fin n) (_ : i ∈ Finset.univ) : ξ.SimpleField (U i) := hH.cell (C.meas i)
  have hF := ξ.simpleField_finsetSum Finset.univ (fun i hi => (hU i hi).smul (c i))
  have hI := ξ.isIntegral_weighted_sum ξ.simple_exists ξ.simple_continuity Finset.univ c hU
    (fun i _ => hX i)
  have he : (fun ω => ∑ i, (if s i then X i ω else -X i ω)) = ∑ i, c i • X i := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, Pi.smul_apply, smul_eq_mul]
    split <;> simp
  rw [← he] at hI
  obtain ⟨Y,hY,hJ⟩ := integral_exists_measurable hF.1 hI.1
  exact ⟨aemeasurable_const.min (hY.congr (tendstoInMeasure_ae_unique hJ.2 hI.2)).eNorm,
    integral_mean_le hF (signed_field_dom C s) hI⟩

theorem cell_mean_le (C : CellPartition D n) (hH : ξ.SimpleField H)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, ξ.IsIntegral ((Prod.fst ⁻¹' C.cell i).indicator H) (X i)) :
    (∫⁻ ω, min 1 (∑ i, min 1 (‖X i ω‖ₑ ^ (2:ℕ))) ∂P) ≤ 100 * ξ.daniellMean H := by
  let m := (Fintype.card (Fin n → Bool) : ℝ≥0∞)
  have hn : m ≠ 0 := by unfold m; exact_mod_cast (Fintype.card_pos (α := Fin n → Bool)).ne'
  have hf : m ≠ ∞ := ENNReal.natCast_ne_top _
  let Y := fun (s : Fin n → Bool) (ω : Ω) =>
    min 1 ‖∑ i, (if s i then X i ω else -X i ω)‖ₑ
  calc
    _ ≤ ∫⁻ ω, 100 * (∑ s, Y s ω) / m ∂P :=
      lintegral_mono fun ω => random_sign_bound (fun i => X i ω)
    _ = 100 * (∑ s, ∫⁻ ω, Y s ω ∂P) / m := by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hn),
        lintegral_const_mul' _ _ (by norm_num : (100:ℝ≥0∞) ≠ ∞),
        lintegral_finsetSum' _ (fun s _ => (signed_mean C hH X hX s).1)]
    _ ≤ 100 * ξ.daniellMean H := by
      apply (ENNReal.div_le_iff hn hf).mpr
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      have h := Finset.sum_le_card_nsmul Finset.univ (fun s => ∫⁻ ω, Y s ω ∂P)
        (ξ.daniellMean H) (fun s _ => (signed_mean C hH X hX s).2)
      simpa only [m, nsmul_eq_mul, Finset.card_univ, mul_comm] using h

end LevyIntegration.Noise
