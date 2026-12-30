module

public import LevyIntegration.Gaussian.CellSign
public import LevyIntegration.Gaussian.CellLimit
public import LevyIntegration.CellExistence

@[expose] public section

/-! # Recovering the capped path energy from sums of cell squares

Test the quadratic variation error on the event where the sum of the
squared cell integrals is at most one. This event can vary with the mesh.
The resulting estimate is uniform in the number of cells.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H : Field d Ω}

private theorem capped_integral_compare [IsProbabilityMeasure P] {Y E : Ω → ℝ}
    (hy : Integrable Y P) (he : Integrable E P) (ha : MeasurableSet {ω | Y ω ≤ 1}) :
    (∫ ω, min 1 (E ω) ∂P) + ((∫ ω in {ω | Y ω ≤ 1}, Y ω ∂P) -
      (∫ ω in {ω | Y ω ≤ 1}, E ω ∂P)) ≤ ∫ ω, min 1 (Y ω) ∂P := by
  let A := {ω | Y ω ≤ 1}
  have hi : Integrable (fun ω => min 1 (E ω)) P := (integrable_const 1).inf he
  have hj : Integrable (fun ω => min 1 (Y ω)) P := (integrable_const 1).inf hy
  have hd : Integrable (fun ω => A.indicator Y ω - A.indicator E ω) P :=
    (hy.indicator ha).sub (he.indicator ha)
  rw [← integral_indicator ha,← integral_indicator ha,
    ← integral_sub (hy.indicator ha) (he.indicator ha),
    ← integral_add hi hd]
  apply integral_mono (hi.add hd) hj
  intro ω
  change min 1 (E ω) + (A.indicator Y ω - A.indicator E ω) ≤ min 1 (Y ω)
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h,indicator_of_mem h,min_eq_right (show Y ω ≤ 1 from h)]
    linarith [min_le_right (1:ℝ) (E ω)]
  · rw [indicator_of_notMem h,indicator_of_notMem h,sub_self,add_zero,
      min_eq_left (le_of_not_ge (show ¬ Y ω ≤ 1 from h))]
    exact min_le_left _ _

private theorem measurable_cell_value (W : ξ.GaussianWhite) (hs : ξ.SimpleField H) :
    ∃ I, Measurable I ∧ W.Integral H I := by
  obtain ⟨X,hx⟩ := W.exists_integral hs.1 hs.finite_energy
  have hm := hx.memLp.aestronglyMeasurable.aemeasurable
  obtain ⟨hp,g,hg,he⟩ := hx
  exact ⟨hm.mk X,hm.measurable_mk,hp,g,hg,hm.ae_eq_mk.symm.trans he⟩

private theorem cap_bound_of_limit (hs : ξ.SimpleField H) {n : ℕ → ℕ}
    {D : Set (ST d)} (C : ∀ j, CellPartition D (n j))
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i))
    (hm : ∀ j i, Measurable (X j i)) {K : ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (hb : ∀ j, (∫⁻ ω, min 1 (∑ i, ‖X j i ω‖ₑ ^ (2:ℕ)) ∂P) ≤ K + e j)
    (he' : Tendsto e atTop (𝓝 0))
    (hl : ∀ A : ℕ → Set Ω, (∀ j, MeasurableSet (A j)) →
      Tendsto (fun j => (∫ ω in A j, ∑ i, X j i ω ^ 2 ∂P) -
        (∫ ω in A j, (pathEnergy H ω).toReal ∂P)) atTop (𝓝 0)) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤ K := by
  let _ := ξ.isProbability
  let E := fun ω => (pathEnergy H ω).toReal
  let Y := fun j ω => ∑ i, X j i ω ^ 2
  let A := fun j => {ω | Y j ω ≤ 1}
  have he : Integrable E P := integrable_toReal_of_lintegral_ne_top
    (measurable_pathEnergy hs.1).aemeasurable hs.finite_energy
  have hy (j) : Integrable (Y j) P :=
    integrable_finsetSum _ (fun i _ => (hx j i).memLp.integrable_sq)
  have ha (j) : MeasurableSet (A j) := measurableSet_le
    (Finset.measurable_sum _ fun i _ => (hm j i).pow_const (2:ℕ)) measurable_const
  have hcap : (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) =
      ENNReal.ofReal (∫ ω, min 1 (E ω) ∂P) := by
    have hi : Integrable (fun ω => min 1 (E ω)) P := (integrable_const 1).inf he
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => le_min zero_le_one ENNReal.toReal_nonneg)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one,ENNReal.ofReal_toReal (simple_pathEnergy_ne_top hs ω)]
  rw [hcap]
  have hlim := (hl A ha).const_add (∫ ω, min 1 (E ω) ∂P)
  rw [add_zero] at hlim
  have hK := he'.const_add K
  rw [add_zero] at hK
  refine le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
    hK (fun j => ?_)
  refine (ENNReal.ofReal_le_ofReal (capped_integral_compare (hy j) he (ha j))).trans
    (le_trans ?_ (hb j))
  have hi : Integrable (fun ω => min 1 (Y j ω)) P := (integrable_const 1).inf (hy j)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
    le_min zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  refine lintegral_mono fun ω => ?_
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
  apply min_le_min le_rfl
  dsimp only [Y]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ => by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

/-- The expected capped path energy of a simple predictable test is
controlled by its Gaussian Daniell mean. -/
theorem pathEnergy_le_mean (hs : ξ.SimpleField H) :
    (∫⁻ ω, min 1 (pathEnergy H ω) ∂P) ≤ 100 * W.rule.mean H := by
  obtain ⟨D,hd,hf,hD⟩ := hs.2.2
  choose n C hc using fun j : ℕ => exists_cells hd hf
    (show 0 < ((j:ℝ≥0∞)+1)⁻¹ from ENNReal.inv_pos.mpr (by finiteness))
  choose X hm hx using fun j i => measurable_cell_value W (hs.cell ((C j).meas i))
  exact cap_bound_of_limit hs C hx hm (e := fun _ => 0)
    (fun j => by simpa using cell_mean_le (C j) hs (X j) (hx j))
    tendsto_const_nhds (fun _ ha => cell_limit C hf hd hc hs hD hx ha)

end LevyIntegration.Noise.GaussianWhite
