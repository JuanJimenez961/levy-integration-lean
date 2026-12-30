module

public import LevyIntegration.Ito.Poisson
public import LevyIntegration.Process
public import LevyIntegration.Variance.White
import all LevyIntegration.Process.Adapted

@[expose] public section

/-! # Compensated L² integral processes for general predictable marks

The mark need not factor as a predictable space-time field times the jump size.
Stopping the retained integrals gives a maximal estimate for their differences.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {μ : Measure (Mark d)} {q : Mark d → ℝ}

/-- Uncompensated cumulative sum of an integrable kernel. -/
def rawPath (μ : Measure (Mark d)) (q : Mark d → ℝ) (t : ℝ≥0) :=
  ∫ a in markTime ⁻¹' Ioc 0 (t:ℝ), q a ∂μ

theorem rawPath_limits (hi : Integrable q μ) (t : ℝ≥0) :
    ContinuousWithinAt (rawPath μ q) (Ici t) t ∧
    Tendsto (rawPath μ q) (𝓝[<] t) (𝓝 (rawPath μ q t - sliceValue μ q t)) := by
  have he : rawPath μ q = fun s : ℝ≥0 => Ito.timePrimitive markTime μ q s -
      Ito.timePrimitive markTime μ q 0 := by
    funext s
    exact (Ito.timePrimitive_sub measurable_markTime hi s.coe_nonneg).symm
  rw [he]
  constructor
  · have ht : Tendsto NNReal.toReal (𝓝[≥] t) (𝓝[≥] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,
        mem_of_superset self_mem_nhdsWithin (fun _ h => NNReal.coe_le_coe.mpr h)⟩
    exact ((Ito.timePrimitive_right measurable_markTime hi (t:ℝ)).tendsto.comp ht).sub_const _
  · have ht : Tendsto NNReal.toReal (𝓝[<] t) (𝓝[<] (t:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,
        mem_of_superset self_mem_nhdsWithin (fun _ h => NNReal.coe_lt_coe.mpr h)⟩
    rw [sliceValue, ← Ito.timePrimitive_sub_prelimit measurable_markTime hi, sub_sub_sub_cancel_left]
    exact ((Ito.timePrimitive_left measurable_markTime hi (t:ℝ)).comp ht).sub_const _

theorem rawPath_cadlag (hi : Integrable q μ) : IsCadlag (rawPath μ q) :=
  ⟨fun t => (rawPath_limits hi t).1.mono Ioi_subset_Ici_self,
    fun t => ⟨_, (rawPath_limits hi t).2⟩⟩

namespace Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {τ : Ω → WithTop ℝ≥0}

def markStop (τ : Ω → WithTop ℝ≥0) (R : MarkField d Ω) : MarkField d Ω := fun ω =>
  {a : Mark d | 0 < markTime a ∧ ((markTime a).toNNReal : WithTop ℝ≥0) ≤ τ ω}.indicator (R ω)

def markUpTo (t : ℝ≥0) (R : MarkField d Ω) : MarkField d Ω := fun ω =>
  (markTime ⁻¹' Ioc 0 (t:ℝ)).indicator (R ω)

theorem RealPredictable.markStop (hR : ξ.RealPredictable R) (hτ : IsStoppingTime ξ.F τ) :
    ξ.RealPredictable (Noise.markStop τ R) := by
  constructor
  · have ht : Measurable (fun z : Ω × Mark d => markTime z.2) :=
      measurable_markTime.comp measurable_snd
    have he : Measurable fun z : Ω × Mark d =>
        ((markTime z.2).toNNReal : WithTop ℝ≥0) := by unfold markTime; fun_prop
    exact hR.measurable.indicator ((measurableSet_lt measurable_const ht).inter (measurableSet_le he
      (hτ.measurable'.comp measurable_fst)))
  · have hm : MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω |
        0 < (z.1:ℝ) ∧ ((z.1:ℝ).toNNReal : WithTop ℝ≥0) ≤ τ z.2} := by
      simp only [Real.toNNReal_coe]
      exact (measurableSet_lt measurable_const
        (measurable_coe_nnreal_real.comp ξ.predictable_time)).inter
          (predictable_stochastic_interval hτ)
    exact hR.predictable.indicator ((hm.preimage measurable_fst).preimage measurable_fst)

theorem RealPredictable.markUpTo (hR : ξ.RealPredictable R) (t : ℝ≥0) :
    ξ.RealPredictable (Noise.markUpTo t R) := by
  have he : Noise.markUpTo t R = Noise.markStop (fun _ => ↑t) R := by
    funext ω a
    simp only [Noise.markUpTo, Noise.markStop, indicator, mem_preimage, mem_Ioc,
      mem_ofPred_eq, ← Real.toNNReal_le_iff_le_coe, WithTop.coe_le_coe]
  rw [he]
  exact hR.markStop (isStoppingTime_const _ t)

omit m in
theorem markUpTo_retain (t : ℝ≥0) (R : MarkField d Ω) (j : ℕ) :
    markUpTo t (retain R j) = retain (markUpTo t R) j := by
  funext ω a
  by_cases h : markTime a ∈ Ioc 0 (t:ℝ)
  · simp only [markUpTo, retain, indicator_of_mem (mem_preimage.mpr h)]
  · simp only [markUpTo, retain, indicator_of_notMem (mt mem_preimage.mp h)]
    simp [above]

theorem RealPredictable.measurable_markUpTo (hR : ξ.RealPredictable R) (t : ℝ≥0) :
    Measurable[(ξ.F t).prod (inferInstance : MeasurableSpace (Mark d))]
      (Function.uncurry (Noise.markUpTo t R)) := by
  let c : ℝ → Iic t := fun s => ⟨min s.toNNReal t, min_le_right _ _⟩
  have mc : Measurable c :=
    ((show Measurable (fun s : ℝ => s.toNNReal) by fun_prop).min measurable_const).subtype_mk
  let B := fun z : Ω × Mark d => R z.1 ((((c z.2.1.1).val : ℝ), z.2.1.2), z.2.2)
  let A := {z : Ω × Mark d | markTime z.2 ∈ Ioc 0 (t:ℝ)}
  have he : Function.uncurry (Noise.markUpTo t R) = A.indicator B := by
    funext z
    by_cases hz : z ∈ A
    · have hc : ((c z.2.1.1).val : ℝ) = z.2.1.1 := by
        dsimp only [c]
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (show z.2.1.1 ≤ (t:ℝ) from hz.2)),
          Real.coe_toNNReal _ (show 0 ≤ z.2.1.1 from hz.1.le)]
      simp only [Function.uncurry, Noise.markUpTo, indicator_of_mem hz, B, hc,
        indicator_of_mem (show z.2 ∈ markTime ⁻¹' Ioc 0 (t:ℝ) from hz), Prod.mk.eta]
    · exact (indicator_of_notMem (show z.2 ∉ markTime ⁻¹' Ioc 0 (t:ℝ) from hz) _).trans
        (indicator_of_notMem hz B).symm
  rw [he]
  have hp := hR.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)] at hp
  have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := t)
  let : MeasurableSpace Ω := ξ.F t
  have mb : Measurable B := hp.comp (((mi.comp
    ((mc.comp measurable_snd.fst.fst).prodMk measurable_fst)).prodMk
      measurable_snd.fst.snd).prodMk measurable_snd.snd)
  exact mb.indicator ((measurable_markTime.comp measurable_snd) measurableSet_Ioc)

theorem RealPredictable.raw_adapted (hR : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω)) (t : ℝ≥0) :
    Measurable[ξ.F t] (fun ω => ∫ a, Noise.markUpTo t R ω a ∂ξ.N ω) := by
  exact adapted_sample t (hR.markUpTo t)
    (fun _ _ ha => indicator_of_notMem ha _)
    (hf.mono fun _ hi => hi.indicator (measurable_markTime measurableSet_Ioc))

theorem RealPredictable.centered_adapted (hR : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω)) :
    Adapted ξ.F (fun t => ξ.centered (Noise.markUpTo t R)) := by
  intro t
  refine (hR.raw_adapted hf t).sub ?_
  have hm := hR.measurable_markUpTo t
  let : MeasurableSpace Ω := ξ.F t
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem centered_path {ω : Ω} (hi : Integrable (R ω) ξ.intensity)
    (hs : Integrable (R ω) (ξ.N ω)) (t : ℝ≥0) :
    ξ.centered (markUpTo t R) ω = ξ.fvPath (R ω) ω t - ξ.fvPath (R ω) ω 0 := by
  rw [centered, markUpTo, integral_indicator (measurable_markTime measurableSet_Ioc),
    integral_indicator (measurable_markTime measurableSet_Ioc), fvPath, fvPath,
    sub_sub_sub_comm (Ito.timePrimitive _ _ _ _),
    Ito.timePrimitive_sub measurable_markTime hs t.coe_nonneg,
    Ito.timePrimitive_sub measurable_markTime hi t.coe_nonneg]

theorem centered_right {ω : Ω} (hi : Integrable (R ω) ξ.intensity)
    (hs : Integrable (R ω) (ξ.N ω)) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => ξ.centered (markUpTo s R) ω) (Ici t) t := by
  simp_rw [centered_path hi hs]
  have ht : Tendsto NNReal.toReal (𝓝[≥] t) (𝓝[≥] (t:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ h => NNReal.coe_le_coe.mpr h)⟩
  exact (((Ito.timePrimitive_right measurable_markTime hs (t:ℝ)).tendsto.sub
    (Ito.timePrimitive_right measurable_markTime hi (t:ℝ)).tendsto).comp ht).sub_const _

theorem centered_left {ω : Ω} (hi : Integrable (R ω) ξ.intensity)
    (hs : Integrable (R ω) (ξ.N ω)) (t : ℝ≥0) :
    Tendsto (fun s => ξ.centered (markUpTo s R) ω) (𝓝[<] t)
      (𝓝 (ξ.centered (markUpTo t R) ω - sliceValue (ξ.N ω) (R ω) t)) := by
  simp_rw [centered_path hi hs]
  rw [← fvPath_jump hi hs, sub_sub_sub_cancel_left]
  have ht : Tendsto NNReal.toReal (𝓝[<] t) (𝓝[<] (t:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ h => NNReal.coe_lt_coe.mpr h)⟩
  exact ((fvPath_left hi hs t).comp ht).sub_const _

end Noise
end LevyIntegration
