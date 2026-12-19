module

public import LevyIntegration.Integrable
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Conditional covariance of future Poisson counts

We compute the first two moments on a past event. For overlapping sets, the
variance formula on their union, intersection and two differences determines
the covariance by polarization.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A : Set Ω} {B C : Set (ST d × ℝ)}

/-- Count minus its deterministic intensity. -/
def centeredCount (ξ : Noise d P) (B : Set (ST d × ℝ)) (ω : Ω) : ℝ :=
  (ξ.N ω B).toReal - (ξ.intensity B).toReal

theorem measurable_centeredCount (ξ : Noise d P) (hB : MeasurableSet B) :
    Measurable (ξ.centeredCount B) :=
  ((Measure.measurable_coe hB).comp ξ.measurable).ennreal_toReal.sub measurable_const

theorem adapted_centeredCount (ξ : Noise d P) (s : ℝ≥0) (hB : MeasurableSet B)
    (hleB : ∀ z ∈ B, z.1.1 ≤ (s : ℝ)) :
    Measurable[ξ.F s] (ξ.centeredCount B) :=
  (ξ.adapted s B hB hleB).ennreal_toReal.sub measurable_const

private theorem succ_mass (r : ℝ≥0) (k : ℕ) :
    ((k+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {k+1} =
      (r : ℝ≥0∞) * poissonMeasure r {k} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal (p := r),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Second moment on an event known before the counting interval starts. -/
theorem second_moment_count (ξ : Noise d P) (s : ℝ≥0)
    (hA : MeasurableSet[ξ.F s] A) (hB : MeasurableSet B)
    (hs : ∀ z ∈ B, (s : ℝ) < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    (∫⁻ ω in A, ξ.N ω B ^ 2 ∂P) = P A * (ξ.intensity B ^ 2 + ξ.intensity B) := by
  let D := fun k : ℕ => A ∩ {ω | ξ.N ω B = (k : ℝ≥0∞)}
  have hp : ∀ k, P (D k) = P A * poissonMeasure (ξ.intensity B).toNNReal {k} :=
    ξ.count_law s hA hB hs hfin
  have hm : ∀ k, MeasurableSet (D k) := fun _ =>
    (ξ.F.le s _ hA).inter (measurableSet_eq_fun
      ((Measure.measurable_coe hB).comp ξ.measurable) measurable_const)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hne
    apply disjoint_left.mpr
    intro ω hi hj
    exact hne (Nat.cast_injective (R := ℝ≥0∞) (hi.2.symm.trans hj.2))
  have he : (⋃ k, D k) =ᵐ[P] A := by
    filter_upwards [ξ.ae_nat_count hB (fun z hz => (s.prop.trans_lt (hs z hz))) hfin] with ω hω
    obtain ⟨k,hk⟩ := hω
    exact ⟨fun h => (iUnion_subset (fun _ => inter_subset_left)) h,
      fun h => mem_iUnion.mpr ⟨k,h,hk⟩⟩
  have hmass : (∑' k, P (D k)) = P A := by
    rw [← measure_iUnion hd hm, measure_congr he]
  have hpow (m : ℕ) : (∫⁻ ω in A, ξ.N ω B ^ m ∂P) =
      ∑' k : ℕ, (k : ℝ≥0∞) ^ m * P (D k) := by
    rw [← setLIntegral_congr he, lintegral_iUnion hm hd]
    apply tsum_congr
    intro k
    rw [setLIntegral_congr_fun (g := fun _ => (k : ℝ≥0∞) ^ m) (hm k)
      (fun _ hx => congrArg (fun x : ℝ≥0∞ => x ^ m) hx.2), setLIntegral_const]
  have hmean : (∑' k : ℕ, (k : ℝ≥0∞) * P (D k)) = P A * ξ.intensity B := by
    simpa only [pow_one] using (hpow 1).symm.trans
      (by simpa only [pow_one] using ξ.mean_count s hA hB hs hfin)
  have hshift (k : ℕ) : ((k+1 : ℕ) : ℝ≥0∞) ^ 2 * P (D (k+1)) =
      ξ.intensity B * ((k : ℝ≥0∞) * P (D k) + P (D k)) := by
    rw [hp, hp, pow_two, mul_assoc, mul_left_comm _ (P A), succ_mass,
      ENNReal.coe_toNNReal hfin, Nat.cast_add, Nat.cast_one]
    ring
  rw [hpow 2, tsum_eq_zero_add' CompleteLattice.summable]
  simp_rw [hshift, ENNReal.tsum_mul_left, tsum_add, hmean, hmass]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
  ring
private theorem count_finite (ξ : Noise d P) (hB : MeasurableSet B)
    (hpos : ∀ z ∈ B, 0 < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    ∀ᵐ ω ∂P, ξ.N ω B ≠ ∞ := by
  filter_upwards [ξ.ae_nat_count hB hpos hfin] with ω hω
  obtain ⟨k,hk⟩ := hω
  exact hk.trans_ne (ENNReal.natCast_ne_top k)

private theorem memLp_count (ξ : Noise d P) (hB : MeasurableSet B)
    (hpos : ∀ z ∈ B, 0 < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    MemLp (fun ω => (ξ.N ω B).toReal) 2 P := by
  let _ := ξ.isProbability
  have hm : Measurable fun ω => ξ.N ω B := (Measure.measurable_coe hB).comp ξ.measurable
  have hi : (∫⁻ ω, ξ.N ω B ^ 2 ∂P) ≠ ∞ := by
    have he := ξ.second_moment_count 0 (A := univ) MeasurableSet.univ hB hpos hfin
    rw [Measure.restrict_univ, measure_univ, one_mul] at he
    exact he.trans_ne (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hfin, hfin⟩)
  rw [memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable]
  simpa only [ENNReal.toReal_pow] using
    integrable_toReal_of_lintegral_ne_top (hm.pow_const (2 : ℕ)).aemeasurable hi

theorem memLp_centeredCount (ξ : Noise d P) (hB : MeasurableSet B)
    (hpos : ∀ z ∈ B, 0 < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    MemLp (ξ.centeredCount B) 2 P := by
  let _ := ξ.isProbability
  exact (ξ.memLp_count hB hpos hfin).sub (memLp_const (ξ.intensity B).toReal)

theorem integrable_centeredCount (ξ : Noise d P) (hB : MeasurableSet B)
    (hpos : ∀ z ∈ B, 0 < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    Integrable (ξ.centeredCount B) P := by
  let _ := ξ.isProbability
  exact (ξ.memLp_centeredCount hB hpos hfin).integrable (by norm_num)

theorem integrable_centeredCount_mul (ξ : Noise d P) (hB : MeasurableSet B)
    (hposB : ∀ z ∈ B, 0 < z.1.1) (hfinB : ξ.intensity B ≠ ∞)
    (hC : MeasurableSet C) (hposC : ∀ z ∈ C, 0 < z.1.1) (hfinC : ξ.intensity C ≠ ∞) :
    Integrable (fun ω => ξ.centeredCount B ω * ξ.centeredCount C ω) P :=
  (ξ.memLp_centeredCount hB hposB hfinB).integrable_mul (ξ.memLp_centeredCount hC hposC hfinC)

private theorem setIntegral_count (ξ : Noise d P) (s : ℝ≥0)
    (hA : MeasurableSet[ξ.F s] A) (hB : MeasurableSet B)
    (hs : ∀ z ∈ B, (s : ℝ) < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    (∫ ω in A, (ξ.N ω B).toReal ∂P) = (P A).toReal * (ξ.intensity B).toReal := by
  have hm : Measurable fun ω => ξ.N ω B := (Measure.measurable_coe hB).comp ξ.measurable
  have hlt := ξ.count_finite hB (fun z hz => s.prop.trans_lt (hs z hz)) hfin
  rw [integral_toReal hm.aemeasurable
    (ae_restrict_of_ae (hlt.mono fun _ h => lt_top_iff_ne_top.mpr h)),
    ξ.mean_count s hA hB hs hfin, ENNReal.toReal_mul]

/-- Centered future counts have mean zero on every past event. -/
theorem setIntegral_centeredCount (ξ : Noise d P) (s : ℝ≥0)
    (hA : MeasurableSet[ξ.F s] A) (hB : MeasurableSet B)
    (hs : ∀ z ∈ B, (s : ℝ) < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    (∫ ω in A, ξ.centeredCount B ω ∂P) = 0 := by
  let _ := ξ.isProbability
  have hi := (ξ.memLp_count hB (fun z hz => s.prop.trans_lt (hs z hz)) hfin).integrable
    (by norm_num)
  unfold centeredCount
  rw [integral_sub hi.integrableOn (integrable_const _), ξ.setIntegral_count s hA hB hs hfin,
    setIntegral_const, smul_eq_mul, Measure.real, sub_self]

/-- The conditional variance equals the intensity. -/
theorem setIntegral_centeredCount_sq (ξ : Noise d P) (s : ℝ≥0)
    (hA : MeasurableSet[ξ.F s] A) (hB : MeasurableSet B)
    (hs : ∀ z ∈ B, (s : ℝ) < z.1.1) (hfin : ξ.intensity B ≠ ∞) :
    (∫ ω in A, ξ.centeredCount B ω ^ 2 ∂P) = (P A).toReal * (ξ.intensity B).toReal := by
  let _ := ξ.isProbability
  have hp := fun z hz => s.prop.trans_lt (hs z hz)
  have hm : Measurable fun ω => ξ.N ω B := (Measure.measurable_coe hB).comp ξ.measurable
  have hlt := ξ.count_finite hB hp hfin
  have hi := ξ.memLp_count hB hp hfin
  have hi' := hi.integrable (by norm_num)
  have he : (∫ ω in A, (ξ.N ω B).toReal ^ 2 ∂P) =
      (P A).toReal * ((ξ.intensity B).toReal ^ 2 + (ξ.intensity B).toReal) := by
    simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal (hm.pow_const (2 : ℕ)).aemeasurable
      (ae_restrict_of_ae (hlt.mono fun _ h => lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top h))),
      ξ.second_moment_count s hA hB hs hfin, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.pow_ne_top hfin) hfin]
  unfold centeredCount
  simp_rw [sub_sq]
  have hdiff : Integrable (fun ω => (ξ.N ω B).toReal ^ 2 -
      2 * (ξ.N ω B).toReal * (ξ.intensity B).toReal) (P.restrict A) :=
    hi.integrable_sq.integrableOn.sub ((hi'.integrableOn.const_mul _).mul_const _)
  rw [integral_add hdiff (integrable_const _),
    integral_sub hi.integrable_sq.integrableOn ((hi'.integrableOn.const_mul _).mul_const _),
    integral_mul_const, integral_const_mul, he, ξ.setIntegral_count s hA hB hs hfin,
    setIntegral_const, smul_eq_mul, Measure.real]
  ring
/-- The count is additive over disjoint measurable sets of finite intensity. -/
theorem centeredCount_union (ξ : Noise d P) (hB : MeasurableSet B)
    (hposB : ∀ z ∈ B, 0 < z.1.1) (hfinB : ξ.intensity B ≠ ∞)
    (hC : MeasurableSet C) (hposC : ∀ z ∈ C, 0 < z.1.1)
    (hfinC : ξ.intensity C ≠ ∞) (hd : Disjoint B C) :
    ξ.centeredCount (B ∪ C) =ᵐ[P] ξ.centeredCount B + ξ.centeredCount C := by
  filter_upwards [ξ.count_finite hB hposB hfinB, ξ.count_finite hC hposC hfinC] with ω hb hc
  simp only [Pi.add_apply, centeredCount, measure_union hd hC,
    ENNReal.toReal_add hb hc, ENNReal.toReal_add hfinB hfinC]
  ring

private theorem count_identities (μ : Measure (ST d × ℝ)) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hb : μ B ≠ ∞) (hc : μ C ≠ ∞) :
    (μ (B ∪ C)).toReal = (μ B).toReal + (μ C).toReal - (μ (B ∩ C)).toReal ∧
    (μ (B \ C)).toReal = (μ B).toReal - (μ (B ∩ C)).toReal ∧
    (μ (C \ B)).toReal = (μ C).toReal - (μ (B ∩ C)).toReal := by
  refine ⟨eq_sub_of_add_eq (measureReal_union_add_inter hC hb hc),
    eq_sub_of_add_eq (measureReal_sdiff_add_inter hC hb), ?_⟩
  rw [inter_comm]
  exact eq_sub_of_add_eq (measureReal_sdiff_add_inter hB hc)

private theorem polarize (ξ : Noise d P) (hB : MeasurableSet B)
    (hposB : ∀ z ∈ B, 0 < z.1.1) (hfinB : ξ.intensity B ≠ ∞)
    (hC : MeasurableSet C) (hposC : ∀ z ∈ C, 0 < z.1.1) (hfinC : ξ.intensity C ≠ ∞) :
    ∀ᵐ ω ∂P, 2 * (ξ.centeredCount B ω * ξ.centeredCount C ω) =
      (ξ.centeredCount (B ∪ C) ω ^ 2 + ξ.centeredCount (B ∩ C) ω ^ 2) -
      (ξ.centeredCount (B \ C) ω ^ 2 + ξ.centeredCount (C \ B) ω ^ 2) := by
  filter_upwards [ξ.count_finite hB hposB hfinB, ξ.count_finite hC hposC hfinC] with ω hb hc
  obtain ⟨h₁,h₂,h₃⟩ := count_identities (ξ.N ω) hB hC hb hc
  obtain ⟨h₄,h₅,h₆⟩ := count_identities ξ.intensity hB hC hfinB hfinC
  simp only [centeredCount, h₁,h₂,h₃,h₄,h₅,h₆]
  ring

/-- On any past event, the covariance of the two future counts comes
from the part of the counting regions that they share. -/
theorem setIntegral_centeredCount_mul (ξ : Noise d P) (s : ℝ≥0)
    (hA : MeasurableSet[ξ.F s] A) (hB : MeasurableSet B)
    (hsB : ∀ z ∈ B, (s : ℝ) < z.1.1) (hfinB : ξ.intensity B ≠ ∞)
    (hC : MeasurableSet C) (hsC : ∀ z ∈ C, (s : ℝ) < z.1.1) (hfinC : ξ.intensity C ≠ ∞) :
    (∫ ω in A, ξ.centeredCount B ω * ξ.centeredCount C ω ∂P) =
      (P A).toReal * (ξ.intensity (B ∩ C)).toReal := by
  have hU : ∀ z ∈ B ∪ C, (s : ℝ) < z.1.1 := fun z hz => hz.elim (hsB z) (hsC z)
  have hI : ∀ z ∈ B ∩ C, (s : ℝ) < z.1.1 := fun z hz => hsB z hz.1
  have hL : ∀ z ∈ B \ C, (s : ℝ) < z.1.1 := fun z hz => hsB z hz.1
  have hR : ∀ z ∈ C \ B, (s : ℝ) < z.1.1 := fun z hz => hsC z hz.1
  have fU : ξ.intensity (B ∪ C) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hfinB,hfinC⟩) (measure_union_le _ _)
  have fI : ξ.intensity (B ∩ C) ≠ ∞ := ne_top_of_le_ne_top hfinB (measure_mono inter_subset_left)
  have fL : ξ.intensity (B \ C) ≠ ∞ := ne_top_of_le_ne_top hfinB (measure_mono sdiff_subset)
  have fR : ξ.intensity (C \ B) ≠ ∞ := ne_top_of_le_ne_top hfinC (measure_mono sdiff_subset)
  have hInt {D : Set (ST d × ℝ)} (hD : MeasurableSet D)
      (hs : ∀ z ∈ D, (s : ℝ) < z.1.1) (hf : ξ.intensity D ≠ ∞) :
      Integrable (fun ω => ξ.centeredCount D ω ^ 2) (P.restrict A) :=
    (ξ.memLp_centeredCount hD (fun z hz => s.prop.trans_lt (hs z hz)) hf).integrable_sq.integrableOn
  have iU := hInt (hB.union hC) hU fU
  have iI := hInt (hB.inter hC) hI fI
  have iL := hInt (hB.diff hC) hL fL
  have iR := hInt (hC.diff hB) hR fR
  have he := integral_congr_ae (μ := P.restrict A) (ae_restrict_of_ae
    (ξ.polarize hB (fun z hz => s.prop.trans_lt (hsB z hz)) hfinB
      hC (fun z hz => s.prop.trans_lt (hsC z hz)) hfinC))
  have iUI : Integrable (fun ω => ξ.centeredCount (B ∪ C) ω ^ 2 +
      ξ.centeredCount (B ∩ C) ω ^ 2) (P.restrict A) := iU.add iI
  have iLR : Integrable (fun ω => ξ.centeredCount (B \ C) ω ^ 2 +
      ξ.centeredCount (C \ B) ω ^ 2) (P.restrict A) := iL.add iR
  rw [integral_const_mul, integral_sub iUI iLR, integral_add iU iI,
    integral_add iL iR, ξ.setIntegral_centeredCount_sq s hA (hB.union hC) hU fU,
    ξ.setIntegral_centeredCount_sq s hA (hB.inter hC) hI fI,
    ξ.setIntegral_centeredCount_sq s hA (hB.diff hC) hL fL,
    ξ.setIntegral_centeredCount_sq s hA (hC.diff hB) hR fR] at he
  obtain ⟨hu,hl,hr⟩ := count_identities ξ.intensity hB hC hfinB hfinC
  rw [hu,hl,hr] at he
  linarith

end LevyIntegration.Noise
