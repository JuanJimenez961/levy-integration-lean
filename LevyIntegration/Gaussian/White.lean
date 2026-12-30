module

public import LevyIntegration.Gaussian.Daniell
public import LevyIntegration.Variance.Operator
public import LevyIntegration.Variance.Test
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-! # Gaussian white noise on the predictable L² space

The normalized operator is constructed in Gaussian.Isonormal from
deterministic Gaussian tests on a filtered probability space.
The jump measure and drift of the filtration carrier play no role.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {I J : Ω → ℝ}

/-- Unit-intensity white noise with its predictable Itô isometry.
Future deterministic integrals are independent of the past, and events
known at the start of an interval can be pulled outside the integral. -/
structure GaussianWhite (ξ : Noise d P) where
  op : ξ.predictableL2 →ₗᵢ[ℝ] Lp ℝ 2 P
  centered : ∀ h, (∫ ω, op h ω ∂P) = 0
  law : ∀ (h : ξ.predictableL2) (f : ST d → ℝ), Measurable f →
    deterministic f =ᵐ[(base d).prod P] h.val →
    P.map (op h) = gaussianReal 0 (Real.toNNReal (‖h‖ ^ 2))
  past : ∀ (s : ℝ≥0) (h : ξ.predictableL2), (∀ᵐ z ∂(base d).prod P, (s:ℝ) < z.1.1 →
    h.val z = 0) → ∃ X : Ω → ℝ, Measurable[ξ.F s] X ∧ X =ᵐ[P] op h
  future : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[ξ.F s] A →
    ∀ (h : ξ.predictableL2) (f : ST d → ℝ), Measurable f →
    deterministic f =ᵐ[(base d).prod P] h.val → (∀ y, y.1 ≤ (s:ℝ) → f y = 0) →
    ∀ B : Set ℝ, MeasurableSet B → P (A ∩ (op h) ⁻¹' B) = P A * P ((op h) ⁻¹' B)
  pullout : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[ξ.F s] A →
    ∀ h k : ξ.predictableL2, (∀ᵐ z ∂(base d).prod P, z.1.1 ≤ (s:ℝ) → h.val z = 0) →
    k.val =ᵐ[(base d).prod P] (Prod.snd ⁻¹' A).indicator (⇑h.val) →
    op k =ᵐ[P] A.indicator (⇑(op h))

theorem SimpleField.finite_energy (hs : ξ.SimpleField H) : fieldEnergy H P ≠ ∞ := by
  let _ := ξ.isProbability
  obtain ⟨_,hr,D,hD,hfin,hz⟩ := hs
  let C := hr.toFinset.sup (fun x => ‖x‖ₑ ^ (2:ℝ))
  have hc : C ≠ ∞ := ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr
    fun v _ => lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hfin) ?_
  calc
    _ ≤ ∫⁻ _ : Ω, C * base d D ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [← lintegral_indicator_const hD C]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy]
        exact Finset.le_sup (f := fun x => ‖x‖ₑ ^ (2:ℝ)) (hr.mem_toFinset.mpr (mem_range_self (y,ω)))
      · simp [hy,hz (y,ω) hy]
    _ = _ := by simp

namespace GaussianWhite

variable (W : ξ.GaussianWhite)

/-- Representatives of the stochastic integral. -/
def Integral (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ξ.Predictable H ∧ ∃ h : ξ.predictableL2, H =ᵐ[(base d).prod P] h.val ∧ I =ᵐ[P] W.op h

theorem exists_integral (hp : ξ.Predictable H) (he : fieldEnergy H P ≠ ∞) :
    ∃ I, W.Integral H I := by
  let _ := ξ.isProbability
  have hm := (fieldEnergy_ne_top_iff hp.measurable).mp he
  let h : ξ.predictableL2 := ⟨hm.toLp H,H,hp,hm.coeFn_toLp.symm⟩
  exact ⟨W.op h,hp,h,hm.coeFn_toLp.symm,EventuallyEq.rfl⟩

variable {W}

theorem Integral.unique (hi : W.Integral H I) (hj : W.Integral H J) : I =ᵐ[P] J := by
  obtain ⟨_,h,hh,hi⟩ := hi
  obtain ⟨_,k,hk,hj⟩ := hj
  have he : h = k := Subtype.ext (Lp.ext (hh.symm.trans hk))
  subst k
  exact hi.trans hj.symm

theorem Integral.memLp (hi : W.Integral H I) : MemLp I 2 P := by
  obtain ⟨_,h,_,he⟩ := hi
  exact (Lp.memLp (W.op h)).ae_eq he.symm

theorem Integral.sub (hi : W.Integral H I) (hj : W.Integral G J) :
    W.Integral (H-G) (I-J) := by
  obtain ⟨hp,h,hh,hi⟩ := hi
  obtain ⟨hq,k,hk,hj⟩ := hj
  refine ⟨hp.sub hq,h-k,(hh.sub hk).trans (Lp.coeFn_sub h.val k.val).symm,?_⟩
  rw [map_sub]
  exact (hi.sub hj).trans (Lp.coeFn_sub _ _).symm

theorem Integral.isometry (hi : W.Integral H I) :
    eLpNorm I 2 P = eLpNorm H 2 ((base d).prod P) := by
  obtain ⟨_,h,hh,hi⟩ := hi
  rw [eLpNorm_congr_ae hi,eLpNorm_congr_ae hh,← Lp.eNorm_def,← Lp.eNorm_def,
    ← ofReal_norm,← ofReal_norm,W.op.norm_map]
  rfl

theorem Integral.mean_zero (hi : W.Integral H I) : (∫ ω, I ω ∂P) = 0 := by
  obtain ⟨_,h,_,he⟩ := hi
  exact (integral_congr_ae he).trans (W.centered h)

theorem Integral.gaussian {f : ST d → ℝ} (hi : W.Integral (deterministic f) I)
    (hf : Measurable f) :
    P.map I = gaussianReal 0 (Real.toNNReal (∫ z, f z ^ 2 ∂base d)) := by
  let _ := ξ.isProbability
  obtain ⟨_,h,hh,he⟩ := hi
  rw [Measure.map_congr he, W.law h f hf hh]
  have hs : ‖h‖ ^ 2 = ∫ z, f z ^ 2 ∂base d := by
    change ‖h.val‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,← sq]
    refine (integral_congr_ae (hh.symm.pow_const 2)).trans ?_
    simpa [deterministic,Pi.pow_apply] using
      (integral_fun_fst (μ := base d) (ν := P) (fun z => f z ^ 2))
  rw [hs]

def rule (W : ξ.GaussianWhite) : ξ.SimpleRule where
  value := W.Integral
  exists_value _ hs := W.exists_integral hs.1 hs.finite_energy
  measurable _ hi := hi.memLp.aestronglyMeasurable.aemeasurable
  unique _ hi hj := hi.unique hj
  sub _ _ hi hj := hi.sub hj

theorem mean_le (W : ξ.GaussianWhite) (H : Field d Ω) :
    W.rule.mean H ≤ eLpNorm H 2 ((base d).prod P) := by
  let _ := ξ.isProbability
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_
  change W.Integral F I at hi
  calc
    _ ≤ ∫⁻ ω, ‖I ω‖ₑ ∂P := lintegral_mono fun _ => min_le_right _ _
    _ = eLpNorm I 1 P := (eLpNorm_one_eq_lintegral_eNorm hi.memLp.aestronglyMeasurable).symm
    _ ≤ eLpNorm I 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    _ = _ := hi.isometry
    _ ≤ _ := eLpNorm_mono_ae hs.1.measurable.aestronglyMeasurable (ae_of_all _ fun z => hb z)

end GaussianWhite
end LevyIntegration.Noise
