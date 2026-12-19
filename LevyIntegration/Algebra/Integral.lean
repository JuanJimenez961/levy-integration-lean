module

public import LevyIntegration.Algebra.Linear

@[expose] public section

/-!
# Countable additivity in probability

For an integrable predictable field H, restricting H to predictable sets B
defines an L⁰-valued random measure. The proof only needs integrability
on the union of the sets. In particular it applies to H = 1 on every
predictable set with deterministic support of finite space-time measure.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {I J : Ω → ℝ}
    {A : Set (ST d × Ω)} {B : ℕ → Set (ST d × Ω)}

/-- A predictable space-time set, using the same conventions as Predictable. -/
structure PredictableRegion (ξ : Noise d P) (A : Set (ST d × Ω)) : Prop where
  measurable : MeasurableSet A
  predictable : MeasurableSet[ξ.F.predictable.prod (borel (Space d))]
    ((fun q : (ℝ≥0 × Ω) × Space d => (((q.1.1 : ℝ), q.2), q.1.2)) ⁻¹' A)

theorem PredictableRegion.iUnion (hB : ∀ j, ξ.PredictableRegion (B j)) :
    ξ.PredictableRegion (⋃ j, B j) := by
  refine ⟨MeasurableSet.iUnion fun j => (hB j).measurable, ?_⟩
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun j => (hB j).predictable

theorem predictableRegion_of_measurable (ξ : Noise d P) {D : Set (ST d)}
    (hD : MeasurableSet D) : ξ.PredictableRegion (Prod.fst ⁻¹' D) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
  refine ⟨hD.preimage measurable_fst, ?_⟩
  rw [← BorelSpace.measurable_eq]
  exact hD.preimage (ht.prodMk measurable_snd)

theorem PredictableRegion.indicator (hA : ξ.PredictableRegion A) (hH : ξ.Predictable H) :
    ξ.Predictable (A.indicator H) :=
  ⟨hH.measurable.indicator hA.measurable, hH.predictable.indicator hA.predictable⟩

theorem admissible_indicator_of_subset (ξ : Noise d P) {C : Set (ST d × Ω)}
    (h : A ⊆ C) (ha : ξ.admissible (C.indicator H)) : ξ.admissible (A.indicator H) := by
  apply ξ.admissible_mono ha
  intro z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem (h hz)]
  · simp [hz]

theorem predictable_finset_sum (ξ : Noise d P) {ι : Type*} (s : Finset ι)
    {F : ι → Field d Ω} (hF : ∀ j, ξ.Predictable (F j)) :
    ξ.Predictable (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ξ.simpleField_zero.1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i).add ih

theorem integral_finset_sum (ξ : Noise d P) {ι : Type*} (s : Finset ι)
    {F : ι → Field d Ω} {K : ι → Ω → ℝ}
    (hF : ∀ j, ξ.Predictable (F j)) (hK : ∀ j, ξ.IsIntegral (F j) (K j)) :
    ξ.IsIntegral (∑ j ∈ s, F j) (∑ j ∈ s, K j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ξ.isIntegral_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hK i).add ih (hF i) (ξ.predictable_finset_sum s hF)

/-- A dominated approximation on the full domain, with arbitrary choices
of representatives for the integrals. -/
theorem IsIntegral.tendsto_of_dominated {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}
    (hi : ξ.IsIntegral H I) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) (ha : ξ.admissible G)
    (hF : ∀ n, ξ.Predictable (F n)) (hK : ∀ n, ξ.IsIntegral (F n) (K n))
    (hb : ∀ n z, |H z - F n z| ≤ |G z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    TendstoInMeasure P K atTop I := by
  have hd := dominated_limit hg ha (fun n => hp.sub (hF n))
    (fun n => ξ.linear hp (hF n) hi (hK n)) hb
    (fun z => by simpa using (tendsto_const_nhds (x := H z)).sub (ht z))
  rw [tendstoInMeasure_iff_norm] at hd ⊢
  intro ε hε
  simpa only [Pi.sub_apply, sub_zero, norm_sub_rev (I _) (K _ _)] using hd ε hε

private theorem partial_indicators {X : Type*} (A : ℕ → Set X) (f : X → ℝ)
    (hd : Pairwise (Function.onFun Disjoint A)) (x : X) :
    (∀ n : ℕ, |(⋃ j, A j).indicator f x - (∑ j ∈ Finset.range n, (A j).indicator f) x| ≤
      |(⋃ j, A j).indicator f x|) ∧
    Tendsto (fun n => (∑ j ∈ Finset.range n, (A j).indicator f) x) atTop
      (𝓝 ((⋃ j, A j).indicator f x)) := by
  classical
  by_cases hx : x ∈ ⋃ j, A j
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have he (n : ℕ) : (∑ i ∈ Finset.range n, (A i).indicator f) x =
        if j < n then f x else 0 := by
      rw [Finset.sum_apply]
      have hz (i : ℕ) (hi : i ≠ j) : (A i).indicator f x = 0 :=
        indicator_of_notMem (fun h => Set.disjoint_left.mp (hd hi) h hj) _
      split
      · rename_i hn
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hn)
          (fun i _ hi => hz i hi), indicator_of_mem hj]
      · rename_i hn
        exact Finset.sum_eq_zero fun i hi => hz i (by
          intro heq
          exact hn (heq ▸ Finset.mem_range.mp hi))
    rw [indicator_of_mem hx]
    refine ⟨fun n => ?_, tendsto_const_nhds.congr' ?_⟩
    · rw [he n]
      split <;> simp
    · filter_upwards [eventually_gt_atTop j] with n hn
      exact ((he n).trans (ite_eq_left hn)).symm
  · have hz (n : ℕ) : (∑ i ∈ Finset.range n, (A i).indicator f) x = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)) _
    simp only [indicator_of_notMem hx, hz, sub_zero, le_refl, implies_true,
      tendsto_const_nhds, and_self]

/-- Countable additivity in probability for the random measure H dΛ.
All integral values may be arbitrary versions. -/
theorem integral_countably_additive (hp : ξ.Predictable H)
    (hB : ∀ j, ξ.PredictableRegion (B j)) (hd : Pairwise (Function.onFun Disjoint B))
    (hi : ξ.IsIntegral ((⋃ j, B j).indicator H) I) {K : ℕ → Ω → ℝ}
    (hk : ∀ j, ξ.IsIntegral ((B j).indicator H) (K j)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n, K j) atTop I := by
  have hU := (PredictableRegion.iUnion hB).indicator hp
  have hF := fun j => (hB j).indicator hp
  exact hi.tendsto_of_dominated hU hU hi.1
    (fun n => ξ.predictable_finset_sum (Finset.range n) hF)
    (fun n => ξ.integral_finset_sum (Finset.range n) hF hk)
    (fun n z => (partial_indicators B H hd z).1 n)
    (fun z => (partial_indicators B H hd z).2)

/-- The random measure H dΛ, defined on each predictable set where H
is admissible. -/
def integralOn (ξ : Noise d P) (H : Field d Ω) (A : Set (ST d × Ω))
    (hp : ξ.Predictable H) (hA : ξ.PredictableRegion A)
    (ha : ξ.admissible (A.indicator H)) : Ω →ₘ[P] ℝ :=
  ξ.integralLinear ⟨A.indicator H, hA.indicator hp, ha⟩

theorem isIntegral_integralOn (hp : ξ.Predictable H) (hA : ξ.PredictableRegion A)
    (ha : ξ.admissible (A.indicator H)) :
    ξ.IsIntegral (A.indicator H) (ξ.integralOn H A hp hA ha) :=
  ξ.isIntegral_integralLinear ⟨A.indicator H, hA.indicator hp, ha⟩

/-- The union's admissibility suffices for every summand. -/
theorem integralOn_iUnion (hp : ξ.Predictable H) (hB : ∀ j, ξ.PredictableRegion (B j))
    (hd : Pairwise (Function.onFun Disjoint B))
    (ha : ξ.admissible ((⋃ j, B j).indicator H)) :
    TendstoInMeasure P (fun n => ∑ j ∈ Finset.range n,
      ⇑(ξ.integralOn H (B j) hp (hB j) (ξ.admissible_indicator_of_subset
        (subset_iUnion B j) ha))) atTop
      (ξ.integralOn H (⋃ j, B j) hp (PredictableRegion.iUnion hB) ha) :=
  integral_countably_additive hp hB hd (isIntegral_integralOn hp _ ha)
    (fun j => isIntegral_integralOn hp (hB j) _)

end LevyIntegration.Noise
