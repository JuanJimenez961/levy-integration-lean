module

public import LevyIntegration.Quadratic.Cover

@[expose] public section

/-! # Gaussian quadratic variation without spatial support or moment restrictions -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

omit m in
theorem stopped_realPath_eq {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : (T.toNNReal : WithTop ℝ≥0) ≤ τ ω) (X : ℝ≥0 → Ω → ℝ) :
    EqOn (realPath X ω) (realPath (stoppedProcess X τ) ω) (Icc 0 T) := by
  intro t ht
  have hl := (WithTop.coe_le_coe.mpr (Real.toNNReal_mono ht.2)).trans h
  have he : capTime t.toNNReal (τ ω) = t.toNNReal := by
    apply WithTop.coe_eq_coe.mp
    rw [capTime_coe,min_eq_left hl]
  exact congrArg (fun u => X u ω) he.symm

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {D : Set (Space d)}

private def window (H : Field d Ω) (j : ℕ) : Field d Ω :=
  (Prod.fst ⁻¹' (Prod.snd ⁻¹' spanningSets (volume : Measure (Space d)) j)).indicator H

private theorem window_predictable (hp : ξ.Predictable H) (j : ℕ) :
    ξ.Predictable (window H j) :=
  hp.cell (measurable_snd (measurableSet_spanningSets _ j))

omit m in
private theorem window_eventually (H : Field d Ω) (z) :
    ∀ᶠ j in atTop, window H j z = H z := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1.2 ∈ ⋃ i, spanningSets volume i by
    rw [iUnion_spanningSets]
    exact mem_univ _)
  filter_upwards [eventually_ge_atTop i] with j hj
  apply indicator_of_mem
  exact spanningSets_mono hj hi

private theorem window_clock (hp : ξ.Predictable H) (he : LocallyFiniteEnergy H P)
    (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun j => realPath (bracket (window H j) (window H j)) ω)
      (realPath (bracket H H) ω) atTop (Icc 0 T) := by
  filter_upwards [product_integrableOn hp hp he he hT] with ω hi
  let F := fun j y => window H j (y,ω) * window H j (y,ω)
  have hm (j) : Measurable (F j) := by
    have hu := (window_predictable hp j).measurable.comp (measurable_prodMk_right (y := ω))
    exact hu.mul hu
  have hl := primitive_uniform (S := slab d) (F := F)
    (fun _ ht => slab_mono _ ht.2) hi (fun j => (hm j).aestronglyMeasurable)
    (fun j y => by
      simp only [F,window,indicator]
      split <;> simp [mul_self_nonneg])
    (fun y => tendsto_const_nhds.congr' ((window_eventually H (y,ω)).mono fun j hj =>
      by simp only [F,hj]))
  rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
  intro ε hε
  filter_upwards [hl ε hε] with j hj
  intro t ht
  rw [bracket_eq_setIntegral ht.1,bracket_eq_setIntegral ht.1]
  exact hj _ ht

private theorem window_error (hp : ξ.Predictable H) (he : LocallySquareIntegrable H P)
    (t : ℝ≥0) :
    Tendsto (fun j => eLpNorm (upTo t (H - window H j)) 2 ((base d).prod P)) atTop (𝓝 0) := by
  refine dominated_norm (hp.upTo t) (he t)
    (fun j => (hp.sub (window_predictable hp j)).upTo t) ?_ ?_
  · intro j z
    simp only [upTo,window,indicator,Pi.sub_apply]
    split_ifs <;> simp
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [window_eventually H z] with j hj
    simp [upTo,indicator,hj]

theorem IsProcess.gridVariation_square (hx : W.IsProcess H X)
    (he : LocallySquareIntegrable H P) (hT : 0 < T) :
    GridVariation P T (realPath X) (realPath (bracket H H)) := by
  let _ := ξ.isProbability
  have hf (j) : LocallyFiniteEnergy (window H j) P := by
    intro t
    filter_upwards [hx.finite t] with ω hω
    refine ne_top_of_le_ne_top hω (pathEnergy_mono (fun z => ?_) ω)
    simp only [upTo,window,indicator]
    split_ifs <;> simp
  choose Y hy _ _ hcy using fun j => W.exists_continuous (window_predictable hx.predictable j) (hf j)
  have hu (j) := hx.sub (hy j)
  have hi (j) : LocallySquareIntegrable (H - window H j) P := by
    intro t
    refine ne_top_of_le_ne_top (he t) (lintegral_mono fun ω =>
      pathEnergy_mono (fun z => ?_) ω)
    simp only [upTo,window,indicator,Pi.sub_apply]
    split_ifs <;> simp
  have hm (j) := (hu j).martingale (hi j)
  have h2 (j t) := ((hu j).integral (hi j) t).memLp
  have ht : Tendsto (fun j => eLpNorm ((X - Y j) T.toNNReal) 2 P) atTop (𝓝 0) := by
    simp_rw [fun j => ((hu j).integral (hi j) T.toNNReal).isometry]
    exact window_error hx.predictable he _
  refine gridVariation_of_approximation (Y := fun j => realPath (Y j)) hT
    (fun _ => hx.adapted.measurable.aemeasurable)
    (fun _ => (bracket_adapted hx.predictable hx.predictable).measurable.aemeasurable)
    ?_ (window_clock hx.predictable hx.finite hT.le) (fun k _ => qsum_small_martingale hT hm h2 ht k)
  intro j
  apply (hy j).window_gridVariation (ae_of_all _ (hcy j)) hT (measurableSet_spanningSets volume j)
    (measure_spanningSets_lt_top _ j).ne
  intro z hz
  apply indicator_of_notMem
  exact hz

/-- The proof localizes at the energy clock. For each positive horizon
there is convergence in probability of the maximum error over all prefixes.
Time strips may have infinite space–time volume. -/
theorem IsProcess.gridVariation (hx : W.IsProcess H X)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hT : 0 < T) :
    GridVariation P T (realPath X) (realPath (bracket H H)) := by
  let _ := ξ.isProbability
  let E := fun n : ℕ => {ω | pathEnergy (upTo T.toNNReal H) ω ≤ n}
  have hm (n) : MeasurableSet (E n) :=
    measurableSet_le (measurable_pathEnergy (hx.predictable.upTo _)) measurable_const
  have he : ∀ᵐ ω ∂P, ∃ n, ω ∈ E n := by
    filter_upwards [hx.finite T.toNNReal] with ω hω
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hω
    exact ⟨n,hn.le⟩
  apply gridVariation_of_cover hm he hT
  intro n
  let τ := budgetTime (energyDensity H) n
  have hs := hx.stopped (budgetTime_stopping (energy_adapted hx.predictable) n)
    hc
  have hf : LocallySquareIntegrable (stopAt τ H) P :=
    fun _ => indicator_energy (stopAt_square hx.predictable (n := n) (fun _ => le_rfl))
  refine ⟨_,_,hs.gridVariation_square hf hT,?_⟩
  filter_upwards [ae_restrict_mem (hm n)] with ω hω
  have hl : (T.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
    unfold τ
    rw [le_budgetTime,past_energy]
    exact hω
  rw [bracket_stopped]
  exact ⟨stopped_realPath_eq hl X,stopped_realPath_eq hl _⟩

end GaussianWhite
end LevyIntegration.Noise
