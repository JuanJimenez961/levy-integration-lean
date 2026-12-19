module

public import LevyIntegration.Extension
public import LevyIntegration.CellSimple
public import LevyIntegration.CellPartition

@[expose] public section

/-! # Uniform control of omitted small jumps across partitions -/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {n : ℕ} {D : Set (ST d)}


def omitted (j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ‖above j (χ x) - χ x‖ₑ ^ (2:ℝ)

theorem measurable_omitted (j : ℕ) : Measurable (omitted j) :=
  (((measurable_above j).comp measurable_χ).sub measurable_χ).eNorm.pow_const _

@[simp] theorem omitted_zero (j : ℕ) : omitted j 0 = 0 := by
  simp [omitted, χ, above]

def Noise.errorMass (ξ : Noise d P) (H : Field d Ω) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ a, omitted j (jump H ω a) ∂ξ.intensity ∂P

theorem Noise.SimpleField.error_limit (hH : ξ.SimpleField H) :
    Tendsto (ξ.errorMass H) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  obtain ⟨m,_,hs⟩ := hH.exists_full_level
  have hf := small_finite hH.1 hH.admissible m
  unfold small at hf
  rw [hs] at hf
  let g := Function.uncurry (jump H)
  have hg : Measurable g := hH.1.jump.measurable
  let D := fun z => ‖χ (g z)‖ₑ ^ (2:ℝ)
  have hm : Measurable D := (measurable_χ.comp hg).eNorm.pow_const _
  have hfin : (∫⁻ z, D z ∂P.prod ξ.intensity) ≠ ∞ := by
    rw [lintegral_prod _ hm.aemeasurable]
    exact hf
  have h : Tendsto (fun j => ∫⁻ z, omitted j (g z) ∂P.prod ξ.intensity) atTop
      (𝓝 (∫⁻ _ : Ω × Mark d, (0:ℝ≥0∞) ∂P.prod ξ.intensity)) := by
    refine tendsto_lintegral_of_dominated_convergence D
      (fun j => (measurable_omitted j).comp hg) ?_ hfin ?_
    · intro j
      filter_upwards with z
      unfold omitted above D
      split <;> simp
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_above (χ (g z))] with j hj
      simp [omitted, hj]
  rw [lintegral_zero] at h
  exact h.congr (fun j => lintegral_prod _ ((measurable_omitted j).comp hg).aemeasurable)


theorem Noise.SimpleField.approx_error (hH : ξ.SimpleField H)
    {I : Ω → ℝ} (hi : ξ.IsIntegral H I) (j : ℕ) :
    (∫⁻ ω, ‖ξ.approx H j ω - I ω‖ₑ ^ (2:ℕ) ∂P) ≤ ξ.errorMass H j := by
  obtain ⟨m,he,hs⟩ := hH.exists_full_level
  obtain ⟨Z,hZ,hI⟩ := ((integral_iff_canonical hH.1).mp hi).2 m
  have hj := approx_split hH.1 hH.admissible m j
  rw [he, Measure.restrict_univ] at hI hj
  have hb := hZ.2.2 ((small_predictable hH.1 hH.admissible m).truncate j)
    (retain_first_finite (by norm_num) j (small_finite hH.1 hH.admissible m))
  refine le_trans (le_of_eq ?_) (hb.trans_eq ?_)
  · apply lintegral_congr_ae
    filter_upwards [hI,hj] with ω ho hw
    rw [hw, ho, Pi.add_apply, add_sub_add_left_eq_sub, ENNReal.rpow_two]
  · unfold small
    rw [hs]
    rfl


theorem Noise.SimpleField.sum_error (hH : ξ.SimpleField H) (C : CellPartition D n) (j : ℕ) :
    ∑ i, ξ.errorMass ((Prod.fst ⁻¹' C.cell i).indicator H) j ≤ ξ.errorMass H j := by
  let U := fun i => (Prod.fst ⁻¹' C.cell i).indicator H
  have hm (i) : Measurable (Function.uncurry (fun ω a => omitted j (jump (U i) ω a))) :=
    (measurable_omitted j).comp (hH.cell (C.meas i)).1.jump.measurable
  unfold Noise.errorMass
  rw [← lintegral_finsetSum (f := fun i ω => ∫⁻ a, omitted j (jump ((Prod.fst ⁻¹' C.cell i).indicator H) ω a) ∂ξ.intensity) _ (fun i _ => (hm i).lintegral_prod_right')]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_finsetSum (f := fun i a => omitted j (jump ((Prod.fst ⁻¹' C.cell i).indicator H) ω a)) _
    (fun i _ => (measurable_omitted j).comp ((hH.cell (C.meas i)).1.jump.path ω))]
  refine lintegral_mono fun a => ?_
  have hz (i) (hi : a.1 ∉ C.cell i) :
      omitted j (jump ((Prod.fst ⁻¹' C.cell i).indicator H) ω a) = 0 := by
    have hx : (a.1,ω) ∉ Prod.fst ⁻¹' C.cell i := hi
    simp [jump, indicator_of_notMem hx]
  by_cases hd : a.1 ∈ D
  · obtain ⟨i,hi⟩ := C.cover a.1 hd
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun k _ hk =>
      hz k (disjoint_left.mp (C.disj (Ne.symm hk)) hi))]
    have hx : (a.1,ω) ∈ Prod.fst ⁻¹' C.cell i := hi
    simp only [jump, indicator_of_mem hx, le_refl]
  · rw [Finset.sum_eq_zero (fun i _ => hz i (fun h => hd (C.sub i h)))]
    exact zero_le

theorem Noise.SimpleField.cell_error (hH : ξ.SimpleField H) (C : CellPartition D n)
    (X : Fin n → Ω → ℝ) (hx : ∀ i, AEMeasurable (X i) P)
    (hi : ∀ i, ξ.IsIntegral ((Prod.fst ⁻¹' C.cell i).indicator H) (X i)) (j : ℕ) :
    (∫⁻ ω, ∑ i, ‖ξ.approx ((Prod.fst ⁻¹' C.cell i).indicator H) j ω - X i ω‖ₑ ^ (2:ℕ) ∂P)
      ≤ ξ.errorMass H j := by
  rw [lintegral_finsetSum' (f := fun i ω => ‖ξ.approx ((Prod.fst ⁻¹' C.cell i).indicator H) j ω - X i ω‖ₑ ^ (2:ℕ)) _ (fun i _ =>
    ((approx_meas (hH.cell (C.meas i)).1 (hi i).1 j).sub (hx i)).eNorm.pow_const (2:ℕ))]
  exact le_trans (Finset.sum_le_sum fun i _ =>
    (hH.cell (C.meas i)).approx_error (hi i) j) (hH.sum_error C j)

end LevyIntegration
