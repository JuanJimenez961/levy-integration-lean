module

public import LevyIntegration.Quadratic.Vector

@[expose] public section

/-! # Polarization of the jump sums on all subintervals -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem squareSlices {μ : Measure (Mark d)} (hs : SimpleSample μ) (R : Mark d → ℝ)
    (hi : IntegrableOn (fun a => R a ^ 2) (markTime ⁻¹' Ioc 0 T) μ) :
    ∀ t ∈ Icc 0 T, HasSum (fun s : Ioc 0 T =>
      (Ioc 0 t).indicator (fun _ => sliceValue μ R s ^ 2) s)
      (cumulative markTime μ (fun a => R a^2) t) := by
  intro t ht
  let f := fun (s x : ℝ) => (Ioc 0 t).indicator (fun _ => x^2) s
  have hfi : Integrable (fun a => f (markTime a) (R a)) μ :=
    (integrable_indicator_iff (measurable_markTime measurableSet_Ioc)).mpr
      (hi.mono_set (preimage_mono (Ioc_subset_Ioc le_rfl ht.2)))
  have hh := hs.hasSum_slices R f (by simp [f,indicator]) hfi
  have hsup : support (fun s => f s (sliceValue μ R s)) ⊆ Ioc 0 T := by
    intro s h
    have hm : s ∈ Ioc 0 t := by
      by_contra hn
      apply h
      exact indicator_of_notMem hn _
    exact Ioc_subset_Ioc le_rfl ht.2 hm
  rw [cumulative,← integral_indicator (measurable_markTime measurableSet_Ioc)]
  exact (hasSum_subtype_iff_of_support_subset hsup).mpr hh

theorem jumpSquare_hasSum (hp : ξ.Predictable H) (ha : ξ.LocallyAdmissible H) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      HasSum (fun s : Ioc 0 T =>
        (Ioc 0 t).indicator (fun _ => sliceValue (ξ.N ω) (jump H ω) s ^ 2) s)
        (realPath (ξ.jumpSquare H) ω t) := by
  filter_upwards [ξ.ae_simpleSample,(hp.upTo T.toNNReal).jump_square (ha _)] with ω hs hi
  rw [transform_upTo H _ (fun x => x ^ 2) (by simp),Real.coe_toNNReal T hT.le,
    integrable_indicator_iff (measurable_markTime measurableSet_Ioc)] at hi
  intro t ht
  rw [jumpSquare_cumulative]
  exact squareSlices hs _ hi t ht

theorem sliceValue_add_mark {μ : Measure (Mark d)} (hs : SimpleSample μ)
    (R S : Mark d → ℝ) (s : ℝ) :
    sliceValue μ (R+S) s = sliceValue μ R s + sliceValue μ S s := by
  by_cases h : s ∈ markTime '' {a | μ {a} ≠ 0}
  · obtain ⟨a,ha,rfl⟩ := h
    simp only [hs.sliceValue_at _ a ha,Pi.add_apply]
  · simp [sliceValue,Measure.restrict_eq_zero.mpr (hs.slice_null h)]

omit m in
theorem sliceValue_add {μ : Measure (Mark d)} (hs : SimpleSample μ)
    (H G : Field d Ω) (ω : Ω) (s : ℝ) :
    sliceValue μ (jump (H+G) ω) s =
      sliceValue μ (jump H ω) s + sliceValue μ (jump G ω) s := by
  have he : jump (H+G) ω = jump H ω + jump G ω := funext fun _ => add_mul _ _ _
  rw [he,sliceValue_add_mark hs]

def jumpCross (ξ : Noise d P) (H G : Field d Ω) (ω : Ω) (t : ℝ) :=
  (realPath (ξ.jumpSquare (H+G)) ω t - realPath (ξ.jumpSquare H) ω t -
    realPath (ξ.jumpSquare G) ω t) / 2

theorem jumpCross_hasSum (hp : ξ.Predictable H) (hg : ξ.Predictable G)
    (ha : ξ.LocallyAdmissible H) (hb : ξ.LocallyAdmissible G)
    (hc : ξ.LocallyAdmissible (H+G)) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      HasSum (fun s : Ioc 0 T => (Ioc 0 t).indicator (fun _ =>
        sliceValue (ξ.N ω) (jump H ω) s * sliceValue (ξ.N ω) (jump G ω) s) s)
        (ξ.jumpCross H G ω t) := by
  filter_upwards [ξ.ae_simpleSample,jumpSquare_hasSum hp ha hT,jumpSquare_hasSum hg hb hT,
    jumpSquare_hasSum (hp.add hg) hc hT] with ω hs h1 h2 h3
  intro t ht
  apply ((((h3 t ht).sub (h1 t ht)).sub (h2 t ht)).div_const 2).congr_fun
  intro s
  simp only [sliceValue_add hs,indicator]
  split <;> ring

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}
variable {ι : Type*} {F : ι → Field d Ω} {V : ι → ℝ≥0 → Ω → ℝ}

theorem jumpCross_interval [Fintype ι] (hv : ∀ i, B.IsProcess (F i) (V i))
    (hr : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t => V i t ω)) (hT : 0 < T) (i j : ι) :
    ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      HasSum (fun s : Ioc 0 T => (Ioc a b).indicator
        (fun _ => jumpValue T (vectorPath V ω) (incrementProduct i j) s) s)
        (ξ.jumpCross (F i) (F j) ω b - ξ.jumpCross (F i) (F j) ω a) := by
  have h (k) := ((B.locally_iff (hv k).predictable).mp (hv k).locally).1
  have hadd := (hv i).add (hv j)
  have hab := ((B.locally_iff hadd.predictable).mp hadd.locally).1
  filter_upwards [vectorPath_jumps hv hr,
    jumpCross_hasSum (hv i).predictable (hv j).predictable (h i) (h j) hab hT] with ω he hs
  intro a b ha hab' hb
  apply ((hs b ⟨ha.trans hab',hb⟩).sub (hs a ⟨ha,hab'.trans hb⟩)).congr_fun
  intro s
  simp only [jumpValue,incrementProduct,he _ s.property.1,indicator,mem_Ioc]
  have hp := s.property.1
  split_ifs <;> grind

end MixedBasis
end LevyIntegration.Noise
