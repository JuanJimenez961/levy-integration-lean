module

public import LevyIntegration.Gaussian.CellCovariation
public import LevyIntegration.Gaussian.LocalValues
import all LevyIntegration.Variance.Covariance

@[expose] public section

/-! # Gaussian covariation for locally square-integrable fields

Stopping both integrands at finite energy gives the L² theory on every
event where the two budgets are respected. These events cover almost
every path, giving convergence in probability on the full space.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

/-- A local value agrees with any square-integrable restriction obtained
by stopping at the energy threshold of another predictable field. -/
theorem LocalIntegral.stopped_eq (hi : W.LocalIntegral H I)
    (hg : ξ.Predictable G) (n : ℕ)
    (hj : W.Integral ((stopRegion G n).indicator H) J) :
    ∀ᵐ ω ∂P, pathEnergy G ω ≤ n → I ω = J ω := by
  have hp := hi.predictable
  choose Y hy using fun k => W.exists_integral ((predictable_stopRegion hp k).indicator hp)
    (stopped_energy hp hi.finite k)
  choose Z hz using fun k => W.exists_integral ((predictable_stopRegion hp k).indicator hj.1)
    (indicator_energy hj.energy)
  have h k : W.Integral ((stopRegion G n).indicator ((stopRegion H k).indicator H)) (Z k) := by
    rw [indicator_indicator,inter_comm,← indicator_indicator]
    exact hz k
  filter_upwards [hi.finite,ae_all_iff.mpr fun k => hi.agrees k _ (hy k),
    ae_all_iff.mpr fun k => (hy k).stopped_eq hg n (h k),
    ae_all_iff.mpr fun k => hj.stopped_eq hp k (hz k)] with ω hw h₁ h₂ h₃
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hw
  exact fun hn => (h₁ k hk.le).trans ((h₂ k hn).trans (h₃ k hk.le).symm)

private theorem stopped_cells (W : ξ.GaussianWhite) {D : Set (ST d)} {n : ℕ → ℕ}
    (C : ∀ j, CellPartition D (n j)) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞)
    (hs : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → H z = 0) (k : ℕ)
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.LocalIntegral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i)) :
    let F := (stopRegion H k).indicator H
    ∃ (Y : ∀ j, Fin (n j) → Ω → ℝ) (J : Ω → ℝ), W.Integral F J ∧
      (∀ᵐ z ∂(base d).prod P, z.1 ∉ D → F z = 0) ∧
      (∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator F) (Y j i)) ∧
      ∀ j i, ∀ᵐ ω ∂P, pathEnergy H ω ≤ k → X j i ω = Y j i ω := by
  let F := (stopRegion H k).indicator H
  obtain ⟨J,hj⟩ := W.exists_integral ((predictable_stopRegion hp k).indicator hp)
    (stopped_energy hp he k)
  choose Y hy using fun j i => W.exists_integral
    ((ξ.predictableRegion_of_measurable ((C j).meas i)).indicator hj.1)
    (indicator_energy hj.energy)
  refine ⟨Y,J,hj,?_,hy,?_⟩
  · filter_upwards [hs] with z hz
    intro h
    simp only [indicator,hz h,ite_self]
  · intro j i
    apply (hx j i).stopped_eq hp k
    rw [indicator_indicator,inter_comm,← indicator_indicator]
    exact hy j i

/-- Under almost surely finite energy, the cell covariation still
converges in probability without any integrability of the path energy. -/
theorem cell_local_covariation_inMeasure {D : Set (ST d)} {n : ℕ → ℕ}
    (C : ∀ j, CellPartition D (n j)) (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) (he' : ∀ᵐ ω ∂P, pathEnergy G ω ≠ ∞)
    (hD : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → H z = 0)
    (hD' : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → G z = 0)
    {X Y : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.LocalIntegral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i))
    (hy : ∀ j i, W.LocalIntegral ((Prod.fst ⁻¹' (C j).cell i).indicator G) (Y j i)) :
    TendstoInMeasure P (fun j ω => ∑ i, X j i ω * Y j i ω) atTop
      (fun ω => ∫ z, H (z,ω) * G (z,ω) ∂base d) := by
  let _ := ξ.isProbability
  let E := fun k : ℕ => {ω | pathEnergy H ω ≤ k ∧ pathEnergy G ω ≤ k}
  have hm k : MeasurableSet (E k) :=
    (measurableSet_le (measurable_pathEnergy hp) measurable_const).inter
      (measurableSet_le (measurable_pathEnergy hg) measurable_const)
  have hcover : ∀ᵐ ω ∂P, ∃ k, ω ∈ E k := by
    filter_upwards [he,he'] with ω hh hg'
    obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt ((max_lt_iff.mpr
      ⟨lt_top_iff_ne_top.mpr hh,lt_top_iff_ne_top.mpr hg'⟩).ne)
    exact ⟨k,max_le_iff.mp hk.le⟩
  refine patch_limit_given hm hcover (fun k => ?_)
  obtain ⟨U,I,hi,h₁,hu,hu'⟩ := stopped_cells W C hp he hD k hx
  obtain ⟨V,J,hj,h₂,hv,hv'⟩ := stopped_cells W C hg he' hD' k hy
  have h := cell_covariation_inMeasure C hf hd hc hi hj h₁ h₂ hu hv
  have h' : TendstoInMeasure (P.restrict (E k)) (fun j ω => ∑ i, U j i ω * V j i ω) atTop
      (fun ω => ∫ z, (stopRegion H k).indicator H (z,ω) *
        (stopRegion G k).indicator G (z,ω) ∂base d) := by
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  refine h'.congr (fun j => ?_) ?_
  · apply (ae_restrict_iff' (hm k)).mpr
    filter_upwards [ae_all_iff.mpr (hu' j),ae_all_iff.mpr (hv' j)] with ω hω hω'
    intro hw
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hω i hw.1,hω' i hw.2]
  · apply (ae_restrict_iff' (hm k)).mpr
    refine ae_of_all _ fun ω hω => integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [indicator_of_mem (mem_stopRegion hω.1 z),indicator_of_mem (mem_stopRegion hω.2 z)]


/-- Every measurable cell admits a local value for a locally integrable
predictable field. -/
theorem exists_local_cell (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) {S : Set (ST d)} (hs : MeasurableSet S) :
    ∃ I, W.LocalIntegral ((Prod.fst ⁻¹' S).indicator H) I := by
  have h := (ξ.predictableRegion_of_measurable hs).indicator hp
  have he' : ∀ᵐ ω ∂P, pathEnergy ((Prod.fst ⁻¹' S).indicator H) ω ≠ ∞ := by
    filter_upwards [he] with ω hω
    refine ne_top_of_le_ne_top hω (lintegral_mono fun y => ?_)
    by_cases hy : y ∈ S <;> simp [energyDensity,hy]
  obtain ⟨I,hi⟩ := W.extension_of_finite_pathEnergy h he'
  exact ⟨I,W.local_of_extension h he' hi⟩

private theorem diagonal_covariation (hp : ξ.Predictable H) (ω : Ω) :
    (∫ z, H (z,ω) * H (z,ω) ∂base d) = (pathEnergy H ω).toReal := by
  simp_rw [← sq]
  exact integral_square (hp.measurable.comp measurable_prodMk_right).aemeasurable

/-- The sum of squared cell integrals converges in L¹ to the path energy
for square-integrable predictable fields. -/
theorem cell_quadratic_variation_L1 {D : Set (ST d)} {n : ℕ → ℕ}
    (C : ∀ j, CellPartition D (n j)) (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hi : W.Integral H I)
    (hD : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → H z = 0)
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i)) :
    Tendsto (fun j => ∫ ω, |(∑ i, X j i ω ^ 2) - (pathEnergy H ω).toReal| ∂P) atTop (𝓝 0) := by
  simpa only [diagonal_covariation hi.1,sq] using
    cell_covariation_L1 C hf hd hc hi hi hD hD hx hx

/-- The diagonal convergence in probability for almost surely finite
energy fields. -/
theorem cell_local_quadratic_variation_inMeasure {D : Set (ST d)} {n : ℕ → ℕ}
    (C : ∀ j, CellPartition D (n j)) (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hp : ξ.Predictable H) (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞)
    (hD : ∀ᵐ z ∂(base d).prod P, z.1 ∉ D → H z = 0)
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.LocalIntegral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i)) :
    TendstoInMeasure P (fun j ω => ∑ i, X j i ω ^ 2) atTop
      (fun ω => (pathEnergy H ω).toReal) := by
  simpa only [diagonal_covariation hp,sq] using
    cell_local_covariation_inMeasure C hf hd hc hp hp he he hD hD hx hx

end LevyIntegration.Noise.GaussianWhite
