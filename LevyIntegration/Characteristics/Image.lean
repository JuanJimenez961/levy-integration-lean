module

public import LevyIntegration.Quadratic

@[expose] public section

/-! # Jump images of the sampled and compensating measures -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration

theorem SimpleSample.lintegral_slices {d : ℕ} {ι : Type*} {μ : Measure (Mark d)}
    (h : SimpleSample μ) (q : ι → Mark d → ℝ) (f : ℝ → (ι → ℝ) → ℝ≥0∞)
    (hz : ∀ t, f t 0 = 0) :
    (∫⁻ a, f (markTime a) (fun i => q i a) ∂μ) =
      ∑' t, f t (fun i => sliceValue μ (q i) t) := by
  let S := markTime '' {a | μ {a} ≠ 0}
  let _ : Countable S := (h.countable.image markTime).to_subtype
  let B := fun t : S => markTime (d := d) ⁻¹' {(t:ℝ)}
  have hm : ∀ t, MeasurableSet (B t) := fun _ => measurable_markTime (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (Subtype.ext ((show _ = (i:ℝ) from hi).symm.trans hj))
  have hu : ∀ᵐ a ∂μ, a ∈ ⋃ t, B t := by
    filter_upwards [h.carried] with a ha
    exact mem_iUnion.mpr ⟨⟨markTime a, a, ha, rfl⟩,rfl⟩
  have he := lintegral_iUnion (μ := μ) hm hd (fun a => f (markTime a) (fun i => q i a))
  rw [Measure.restrict_eq_self_of_ae_mem hu] at he
  symm
  apply HasSum.tsum_eq
  apply (hasSum_subtype_iff_of_support_subset (s := S) ?_).mp
  · rw [he]
    apply CompleteLattice.summable.hasSum.congr_fun
    rintro ⟨t,a,ha,rfl⟩
    change f _ (fun i => sliceValue μ (q i) (markTime a)) =
      ∫⁻ b in markTime ⁻¹' {markTime a}, f (markTime b) (fun i => q i b) ∂μ
    simp only [h.sliceValue_at _ a ha,h.slice a ha,lintegral_dirac]
  · intro t ht
    by_contra he'
    apply ht
    have eq : (fun i => sliceValue μ (q i) t) = 0 := by
      funext i
      simp [sliceValue,Measure.restrict_eq_zero.mpr (h.slice_null he')]
    exact (congrArg (f t) eq).trans (hz t)

end LevyIntegration

namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {ι : Type*} {U : ι → MarkField d Ω}

def timeVector (U : ι → MarkField d Ω) (ω : Ω) (a : Mark d) : ℝ≥0 × (ι → ℝ) :=
  ((markTime a).toNNReal,fun i => U i ω a)

theorem timeVector_measurable (hp : ∀ i, ξ.RealPredictable (U i)) (ω : Ω) :
    Measurable (timeVector U ω) :=
  (continuous_real_toNNReal.measurable.comp measurable_markTime).prodMk
    (Measurable.of_eval fun i => (hp i).path ω)

/-- Image on time and transformed mark, discarding zero vectors. -/
def jumpImage (μ : Measure (Mark d)) (U : ι → MarkField d Ω) (ω : Ω) :=
  (μ.map (timeVector U ω)).restrict {p | p.2 ≠ 0}

def jumpMeasure (ξ : Noise d P) (F : ι → Field d Ω) (ω : Ω) :=
  jumpImage (ξ.N ω) (jump ∘ F) ω

def jumpCompensator (ξ : Noise d P) (F : ι → Field d Ω) (ω : Ω) :=
  jumpImage ξ.intensity (jump ∘ F) ω

def offZero (φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞) (p : (ℝ≥0 × Ω) × (ι → ℝ)) :=
  {q : (ℝ≥0 × Ω) × (ι → ℝ) | q.2 ≠ 0}.indicator φ p

omit m in
theorem offZero_zero (φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    offZero φ ((t,ω),0) = 0 := by simp [offZero]

def PredictableTest (ξ : Noise d P) (φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞) : Prop :=
  Measurable[ξ.F.predictable.prod (MeasurableSpace.pi)] φ

variable {φ : (ℝ≥0 × Ω) × (ι → ℝ) → ℝ≥0∞}

variable [Fintype ι]

theorem PredictableTest.offZero (h : ξ.PredictableTest φ) : ξ.PredictableTest (Noise.offZero φ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  exact Measurable.indicator h (measurableSet_eq_fun measurable_snd measurable_const).compl

omit [Fintype ι] in
theorem PredictableTest.section_measurable (h : ξ.PredictableTest φ) (ω : Ω) :
    Measurable (fun p : ℝ≥0 × (ι → ℝ) => φ ((p.1,ω),p.2)) := by
  have hm : Measurable[_,ξ.F.predictable] (fun t : ℝ≥0 => (t,ω)) :=
    measurable_prodMk_right.mono le_rfl (measurableSpace_le_predictable_of_measurableSet
      (fun _ ha => (measurableSet_singleton _).prod (ξ.F.le _ _ ha))
      (fun _ _ ha => measurableSet_Ioi.prod (ξ.F.le _ _ ha)))
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  exact Measurable.comp h ((hm.comp measurable_fst).prodMk measurable_snd)

theorem lintegral_jumpImage (hu : ∀ i, ξ.RealPredictable (U i)) (h : ξ.PredictableTest φ)
    (ω : Ω) (μ : Measure (Mark d)) :
    (∫⁻ p, φ ((p.1,ω),p.2) ∂jumpImage μ U ω) =
      ∫⁻ a, offZero φ (((markTime a).toNNReal,ω),fun i => U i ω a) ∂μ := by
  have hn : MeasurableSet {p : ℝ≥0 × (ι → ℝ) | p.2 ≠ 0} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  rw [jumpImage,← lintegral_indicator hn,
    lintegral_map ((h.section_measurable ω).indicator hn) (timeVector_measurable hu ω)]
  rfl

end LevyIntegration.Noise
