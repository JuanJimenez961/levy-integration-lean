module

public import LevyIntegration.Quadratic.Strips

@[expose] public section

/-! # Time density of the Gaussian covariation -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

def slab (d : ℕ) (t : ℝ) : Set (ST d) := Ioc 0 t ×ˢ univ

theorem measurableSet_slab (d : ℕ) (t : ℝ) : MeasurableSet (slab d t) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem slab_mono (d : ℕ) : Monotone (slab d) :=
  fun _ _ h _ hs => ⟨⟨hs.1.1,hs.1.2.trans h⟩,hs.2⟩

theorem restrict_slab (d : ℕ) (t : ℝ) :
    (base d).restrict (slab d t) = (volume.restrict (Ioc 0 t)).prod volume := by
  rw [base,slab,← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]

theorem slab_continuous {f : ST d → ℝ} (hf : IntegrableOn f (slab d T) (base d)) :
    ContinuousOn (fun t => ∫ y in slab d t, f y ∂base d) (Icc 0 T) := by
  have h (t) (ht : t ≤ T) :
      Integrable f ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [← restrict_slab]
    exact hf.mono_set (slab_mono d ht)
  refine (intervalIntegral.continuousOn_primitive
    (show IntegrableOn (fun s => ∫ x, f (s,x)) (Icc 0 T) volume from
      IntegrableOn.congr_set_ae (h T le_rfl).integral_prod_left Ioc_ae_eq_Icc.symm)).congr ?_
  intro t ht
  dsimp only
  rw [restrict_slab,integral_prod _ (h t ht.2)]

namespace GaussianWhite

variable {W : ξ.GaussianWhite} {D : Set (Space d)}

/-- The density is a spatial integral. It may be assigned any value at
exceptional times where the spatial integral is undefined. -/
def density (H G : Field d Ω) (ω : Ω) (s : ℝ) :=
  ∫ x, H ((s,x),ω) * G ((s,x),ω)

omit m in
theorem upTo_product {t : ℝ} (ht : 0 ≤ t) (H G : Field d Ω) (ω : Ω) :
    (fun y => upTo t.toNNReal H (y,ω) * upTo t.toNNReal G (y,ω)) =
      (slab d t).indicator (fun y => H (y,ω) * G (y,ω)) := by
  funext y
  simp only [upTo,slab,indicator,mem_prod,mem_Ioc,mem_ofPred_eq,mem_univ,and_true,
    Real.coe_toNNReal _ ht]
  split <;> simp

omit m in
theorem bracket_eq_setIntegral {t : ℝ} (ht : 0 ≤ t) (H G : Field d Ω) (ω : Ω) :
    realPath (bracket H G) ω t = ∫ y in slab d t, H (y,ω) * G (y,ω) ∂base d := by
  rw [realPath,bracket,upTo_product ht,integral_indicator (measurableSet_slab _ _)]

theorem product_integrableOn (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallyFiniteEnergy H P) (hf : LocallyFiniteEnergy G P) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (fun y => H (y,ω) * G (y,ω)) (slab d T) (base d) := by
  filter_upwards [he T.toNNReal,hf T.toNNReal] with ω h1 h2
  have hu := (pathEnergy_ne_top_iff (hp.upTo _) ω).mp h1
  have hv := (pathEnergy_ne_top_iff (hg.upTo _) ω).mp h2
  apply (integrable_indicator_iff (measurableSet_slab _ _)).mp
  rw [← upTo_product hT]
  exact hu.integrable_mul hv

theorem bracket_density (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallyFiniteEnergy H P) (hf : LocallyFiniteEnergy G P) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (density H G ω) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, realPath (bracket H G) ω t = ∫ s in Ioc 0 t, density H G ω s := by
  filter_upwards [product_integrableOn hp hg he hf hT] with ω hi
  have h (t) (ht : t ≤ T) :
      Integrable (fun y => H (y,ω) * G (y,ω)) ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [← restrict_slab]
    exact hi.mono_set (slab_mono _ ht)
  refine ⟨IntegrableOn.congr_set_ae (h T le_rfl).integral_prod_left Ioc_ae_eq_Icc.symm,
    fun t ht => ?_⟩
  rw [bracket_eq_setIntegral ht.1,restrict_slab,integral_prod _ (h t ht.2)]
  rfl

theorem bracket_continuous (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (he : LocallyFiniteEnergy H P) (hf : LocallyFiniteEnergy G P) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ContinuousOn (realPath (bracket H G) ω) (Icc 0 T) := by
  filter_upwards [bracket_density hp hg he hf hT] with ω hω
  exact (intervalIntegral.continuousOn_primitive hω.1).congr hω.2

theorem IsProcess.window_gridVariation (hx : W.IsProcess H X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hT : 0 < T) (hd : MeasurableSet D) (hf : volume D ≠ ∞)
    (hs : ∀ z, z.1.2 ∉ D → H z = 0) :
    GridVariation P T (realPath X) (realPath (bracket H H)) := by
  let _ := ξ.isProbability
  refine gridVariation_of_continuous hT (fun _ => hx.adapted.measurable.aemeasurable)
    (fun _ => (bracket_adapted hx.predictable hx.predictable).measurable.aemeasurable) ?_
    (bracket_continuous hx.predictable hx.predictable hx.finite hx.finite hT.le)
    (fun _ ht => hx.clampSum hT hd hf hs ht)
  filter_upwards [hc] with ω hω
  exact (hω.comp (show Continuous Real.toNNReal by fun_prop)).continuousOn

end GaussianWhite
end LevyIntegration.Noise
