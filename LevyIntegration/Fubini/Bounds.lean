module

public import LevyIntegration.Fubini.Poisson
public import LevyIntegration.Process.Canonical

@[expose] public section

/-! # Changing the split between compensated and uncompensated jumps -/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise
open Fubini

variable {α : Type*} [ma : MeasurableSpace α] {ρ : Measure α}
    {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : α → Field d Ω} {R U : α → MarkField d Ω}

variable {K D : Field d Ω} {F L : MarkField d Ω} {I : Ω → ℝ}

theorem truncation_split_bound (x y : ℝ) :
    (min 1 |x+y|)^2 + |above 0 (x+y)| ≤ 4 * (x^2 + |y|) := by
  have h := abs_add_le x y
  by_cases hu : |x+y| ≤ 1
  · have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (x+y))
    simp only [min_eq_right hu,above,Nat.cast_zero,zero_add,div_one,not_lt.mpr hu,
      ↓reduceIte,abs_zero,add_zero]
    nlinarith [sq_nonneg (|x+y| - |x|),sq_abs x,abs_nonneg y,
      mul_le_mul_of_nonneg_right hu (abs_nonneg y),sq_nonneg x]
  · have hv := lt_of_not_ge hu
    simp only [min_eq_left hv.le,above,Nat.cast_zero,zero_add,div_one,hv,↓reduceIte]
    nlinarith [sq_nonneg (|x| - 1/2),sq_abs x,abs_nonneg y]

omit m in
theorem jump_split (K : Field d Ω) :
    smallMark K = jump K - retain (jump K) 0 := by
  funext ω z
  simp only [smallMark,retain,Pi.sub_apply,χ,above,Nat.cast_zero,zero_add,div_one]
  by_cases h : |jump K ω z| ≤ 1
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

/-- The canonical cutoff is admissible in L² + L¹ for any split
into a square-integrable mark and an absolutely integrable mark. -/
theorem split_bounds (hp : ξ.Predictable K) (he : jump K = F+L)
    (hf : MemLp (uncurry F) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry L) (P.prod ξ.intensity)) :
    MemLp (uncurry (smallMark K)) 2 (P.prod ξ.intensity) ∧
    Integrable (uncurry (retain (jump K) 0)) (P.prod ξ.intensity) ∧
    Integrable (uncurry (smallMark K - F)) (P.prod ξ.intensity) := by
  have hb := (hf.integrable_sq.add hl.abs).const_mul 4
  have h (p : Ω × Mark d) : (min 1 |jump K p.1 p.2|)^2 +
      |above 0 (jump K p.1 p.2)| ≤ 4 * (F p.1 p.2 ^ 2 + |L p.1 p.2|) := by
    rw [he]
    exact truncation_split_bound _ _
  have ht : Integrable (uncurry (retain (jump K) 0)) (P.prod ξ.intensity) := by
    refine hb.mono' (hp.jump.truncate 0).measurable.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h p)
  refine ⟨(memLp_two_iff_integrable_sq hp.smallMark.measurable.aestronglyMeasurable).mpr
    (hb.mono' (hp.smallMark.measurable.pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)),ht,?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hu : |χ (jump K p.1 p.2)| ≤ min 1 |jump K p.1 p.2| := by
      refine le_min (abs_χ_le_one _) ?_
      unfold χ
      split <;> simp
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (h p))
  · rw [jump_split,show jump K - retain (jump K) 0 - F = L - retain (jump K) 0 by
      rw [he]; abel]
    exact hl.sub ht

theorem split_moment (hp : ξ.Predictable K) (he : jump K = F+L)
    (hf : MemLp (uncurry F) 2 (P.prod ξ.intensity))
    (hl : Integrable (uncurry L) (P.prod ξ.intensity)) :
    ∀ᵐ ω ∂P, (∫⁻ y, scaledMoment ξ.ν 2 (K (y,ω)) ∂base d) ≠ ∞ := by
  have := ξ.isProbability
  have := ξ.sigmaFinite
  let f := fun p : Ω × Mark d => (min 1 |jump K p.1 p.2|)^2
  have hi : Integrable f (P.prod ξ.intensity) := by
    refine ((hf.integrable_sq.add hl.abs).const_mul 4).mono'
      ((measurable_const.min (continuous_abs.measurable.comp hp.jump.measurable)).pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [f,he,Pi.add_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (truncation_split_bound _ _)
  filter_upwards [hi.prod_right_ae] with ω hω
  have h := hω.hasFiniteIntegral
  have hm : Measurable (fun z => f (ω,z)) :=
    (measurable_const.min (continuous_abs.measurable.comp (hp.jump.path ω))).pow_const _
  rw [hasFiniteIntegral_def,intensity,lintegral_prod _ hm.eNorm.aemeasurable] at h
  refine ne_top_of_le_ne_top h.ne (lintegral_mono fun y => lintegral_mono fun z => ?_)
  change (min 1 ‖K (y,ω) * z‖ₑ) ^ (2:ℝ) ≤ ‖(min 1 |K (y,ω) * z|)^2‖ₑ
  rw [eNorm_pow,ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (show 0 ≤ min 1 |K (y,ω) * z| by positivity),
    ENNReal.ofReal_min,ENNReal.ofReal_one]

/-- Drift and sample terms use the same correction with opposite signs. -/
def AdjustedDrift (ξ : Noise d P) (K : Field d Ω) (F : MarkField d Ω) (D : Field d Ω) : Prop :=
  ∀ᵐ ω ∂P, Integrable (fun y => D (y,ω)) (base d) ∧
    ∀ᵐ y ∂base d, ξ.drift (K (y,ω)) =
      D (y,ω) + ∫ z, (smallMark K - F) ω (y,z) ∂ξ.ν

theorem AdjustedDrift.identity (hd : ξ.AdjustedDrift K F D)
    (hc : Integrable (uncurry (smallMark K - F)) (P.prod ξ.intensity)) :
    ∀ᵐ ω ∂P, Integrable (fun y => ξ.drift (K (y,ω))) (base d) ∧
      (∫ y, ξ.drift (K (y,ω)) ∂base d) =
        (∫ y, D (y,ω) ∂base d) + ∫ z, (smallMark K - F) ω z ∂ξ.intensity := by
  have := ξ.isProbability
  have := ξ.sigmaFinite
  filter_upwards [hd,hc.prod_right_ae] with ω h hω
  have hu : Integrable ((smallMark K - F) ω) ((base d).prod ξ.ν) := hω
  refine ⟨(h.1.add hu.integral_prod_left).congr (EventuallyEq.symm h.2),?_⟩
  rw [integral_congr_ae (show (fun y => ξ.drift (K (y,ω))) =ᵐ[base d]
      (fun y => D (y,ω) + ∫ z, (smallMark K - F) ω (y,z) ∂ξ.ν) from h.2),
    integral_add h.1 hu.integral_prod_left,intensity,integral_prod _ hu]

end LevyIntegration.Noise
