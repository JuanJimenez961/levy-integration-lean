module

public import LevyIntegration.Ito.Primitive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Set.Union

@[expose] public section

/-! Adapted from StablePAM/ComparisonItoGrid.lean.

 Integrals over a uniform time grid converge using the open-left and closed-right limits. -/
open MeasureTheory Set Filter Function
open scoped Topology
namespace LevyIntegration.Ito

noncomputable def itoMesh (T : ℝ) (n : ℕ) := T / (n + 1 : ℝ)
noncomputable def itoNode (T : ℝ) (n i : ℕ) := i * itoMesh T n

@[simp] theorem itoNode_zero (T : ℝ) (n : ℕ) : itoNode T n 0 = 0 := by simp [itoNode]
@[simp] theorem itoNode_last (T : ℝ) (n : ℕ) : itoNode T n (n+1) = T := by
  simp only [itoNode,itoMesh,Nat.cast_add,Nat.cast_one]
  field_simp

theorem itoNode_succ (T : ℝ) (n i : ℕ) : itoNode T n (i+1) = itoNode T n i + itoMesh T n := by
  simp [itoNode,add_mul]

theorem itoNode_mono {T : ℝ} (hT : 0 < T) (n : ℕ) : StrictMono (itoNode T n) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (div_pos hT (by positivity))

theorem itoMesh_tendsto (T : ℝ) : Tendsto (itoMesh T) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) _ _
  simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul T

private theorem grid_cell {T s : ℝ} (hs : s ∈ Ioc 0 T) (n : ℕ) :
    ∃ i ∈ Finset.range (n+1), s ∈ Ioc (itoNode T n i) (itoNode T n (i+1)) := by
  have h := Ioc_subset_biUnion_Ioc (n+1) (itoNode T n) (by simpa using hs)
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨hi,hz⟩ := mem_iUnion.mp hi
  exact ⟨i,hi,hz⟩

private theorem grid_cell_unique {T s : ℝ} (hT : 0 < T) {n i j : ℕ}
    (hi : s ∈ Ioc (itoNode T n i) (itoNode T n (i+1)))
    (hj : s ∈ Ioc (itoNode T n j) (itoNode T n (j+1))) : i = j := by
  have h := (itoNode_mono hT n).monotone
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim ((not_lt.mpr (hi.2.trans (h he))) hj.1)
  · exact he
  · exact False.elim ((not_lt.mpr (hj.2.trans (h he))) hi.1)

theorem itoNode_mem {T : ℝ} (hT : 0 < T) {n i : ℕ} (hi : i ≤ n+1) :
    itoNode T n i ∈ Icc 0 T := by
  have h := (itoNode_mono hT n).monotone
  exact ⟨by simpa using h (Nat.zero_le i),by simpa using h hi⟩

theorem grid_enclosing_tendsto {T s : ℝ} {i : ℕ → ℕ}
    (hi : ∀ n, s ∈ Ioc (itoNode T n (i n)) (itoNode T n (i n+1))) :
    Tendsto (fun n => itoNode T n (i n)) atTop (𝓝[<] s) ∧
    Tendsto (fun n => itoNode T n (i n+1)) atTop (𝓝[≥] s) := by
  have h := itoMesh_tendsto T
  have hm : Tendsto (fun n => s - itoMesh T n) atTop (𝓝 s) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h
  have hp : Tendsto (fun n => s + itoMesh T n) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add h
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hi n).1⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hi n).2⟩⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hm tendsto_const_nhds _ (fun n => (hi n).1.le)
    intro n
    have he := (hi n).2
    rw [itoNode_succ] at he
    linarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun n => (hi n).2) _
    intro n
    change itoNode T n (i n+1) ≤ s + itoMesh T n
    rw [itoNode_succ]
    exact add_le_add_left (hi n).1.le _

/-- Dominated convergence for a sum of cell integrals. The two time arguments
of the integrand tend to the evaluation time from the strict left and the weak right. -/
theorem grid_cell_integrals_tendsto {A : Type*} [MeasurableSpace A] {ν : Measure A} {τ : A → ℝ}
    (hτ : Measurable τ) {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ → A → ℝ} {g w : A → ℝ}
    (hw : IntegrableOn w (τ ⁻¹' Ioc 0 T) ν)
    (hF : ∀ l r, Measurable (F l r))
    (hB : ∀ l ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ z, τ z ∈ Ioc 0 T → ‖F l r z‖ ≤ w z)
    (hlim : ∀ᵐ z ∂ν.restrict (τ ⁻¹' Ioc 0 T), ∀ l r : ℕ → ℝ,
      Tendsto l atTop (𝓝[<] τ z) → Tendsto r atTop (𝓝[≥] τ z) →
      (∀ n, l n ∈ Icc 0 T) → (∀ n, r n ∈ Icc 0 T) →
      Tendsto (fun n => F (l n) (r n) z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1),
      ∫ z in τ ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1)),
        F (itoNode T n i) (itoNode T n (i+1)) z ∂ν) atTop
      (𝓝 (∫ z in τ ⁻¹' Ioc 0 T, g z ∂ν)) := by
  classical
  let S := τ ⁻¹' Ioc 0 T
  let cell := fun n i => τ ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1))
  let f := fun n i => (cell n i).indicator (F (itoNode T n i) (itoNode T n (i+1)))
  let G := fun n z => ∑ i ∈ Finset.range (n+1), f n i z
  have hcell (n i) : MeasurableSet (cell n i) := hτ measurableSet_Ioc
  have hs : ∀ᵐ z ∂ν.restrict S, z ∈ S := ae_restrict_mem (hτ measurableSet_Ioc)
  have inL (n i) (hi : i ∈ Finset.range (n+1)) : itoNode T n i ∈ Icc 0 T :=
    itoNode_mem hT ((Finset.mem_range.mp hi).le)
  have inR (n i) (hi : i ∈ Finset.range (n+1)) : itoNode T n (i+1) ∈ Icc 0 T :=
    itoNode_mem hT (Finset.mem_range.mp hi)
  have hfm (n i) : Measurable (f n i) := (hF _ _).indicator (hcell n i)
  have chosen (n z i) (hi : i ∈ Finset.range (n+1)) (hz : z ∈ cell n i) :
      G n z = F (itoNode T n i) (itoNode T n (i+1)) z := by
    dsimp only [G]
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hz _
    · intro k _ hki
      have hh : z ∉ cell n k := fun hk => hki (grid_cell_unique hT hk hz)
      exact indicator_of_notMem hh _
    · exact fun h => (h hi).elim
  have hb (n) : ∀ᵐ z ∂ν.restrict S, ‖G n z‖ ≤ w z := by
    filter_upwards [hs] with z hz
    obtain ⟨i,hi,hz'⟩ := grid_cell hz n
    rw [chosen n z i hi hz']
    exact hB _ (inL n i hi) _ (inR n i hi) z hz
  have hpt : ∀ᵐ z ∂ν.restrict S, Tendsto (fun n => G n z) atTop (𝓝 (g z)) := by
    filter_upwards [hs,hlim] with z hz h
    choose i hi hcell' using grid_cell hz
    have H := grid_enclosing_tendsto hcell'
    exact (h _ _ H.1 H.2 (fun n => inL n (i n) (hi n)) (fun n => inR n (i n) (hi n))).congr
      (fun n => (chosen n z (i n) (hi n) (hcell' n)).symm)
  have hsum := tendsto_integral_of_dominated_convergence w
    (fun n => (Finset.measurable_sum _ fun i _ => hfm n i).aestronglyMeasurable) hw hb hpt
  apply hsum.congr
  intro n
  have hfi (i) (hi : i ∈ Finset.range (n+1)) : Integrable (f n i) (ν.restrict S) := by
    apply hw.mono' (hfm n i).aestronglyMeasurable
    filter_upwards [hs] with z hz
    exact (norm_indicator_le_norm_self _ z).trans (hB _ (inL n i hi) _ (inR n i hi) z hz)
  rw [integral_finsetSum _ hfi]
  apply Finset.sum_congr rfl
  intro i hi
  have hsub : cell n i ⊆ S := fun z hz => ⟨(inL n i hi).1.trans_lt hz.1,hz.2.trans (inR n i hi).2⟩
  simp only [f,integral_indicator (hcell n i),Measure.restrict_restrict (hcell n i),inter_eq_left.mpr hsub]
  rfl

end LevyIntegration.Ito
