module

public import LevyIntegration.Extension
public import LevyIntegration.CellSimple

@[expose] public section

/-!
# The Daniell mean controls integrals of dominated admissible fields

Approximate the positive and negative parts from below. Domination of
both the approximation and its error permits passage to the limit in
probability. Fatou's lemma on a subsequence gives the bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def lower (j : ℕ) : SimpleFunc ℝ ℝ :=
  (SimpleFunc.eapprox ENNReal.ofReal j).map ENNReal.toReal

private theorem lower_bounds (j : ℕ) (x : ℝ) :
    0 ≤ lower j x ∧ lower j x ≤ max x 0 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [← ENNReal.toReal_ofReal']
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  exact le_trans (le_iSup (fun k => SimpleFunc.eapprox ENNReal.ofReal k x) j)
    (SimpleFunc.iSup_eapprox_apply (by fun_prop : Measurable ENNReal.ofReal) x).le

private theorem lower_tendsto (x : ℝ) : Tendsto (fun j => lower j x) atTop (𝓝 (max x 0)) := by
  rw [← ENNReal.toReal_ofReal']
  exact (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (SimpleFunc.tendsto_eapprox (by fun_prop : Measurable ENNReal.ofReal) x)

private def inward (j : ℕ) (x : ℝ) := lower j x - lower j (-x)

private theorem inward_bounds (j : ℕ) (x : ℝ) :
    |inward j x| ≤ |x| ∧ |x - inward j x| ≤ |x| := by
  have h := lower_bounds j x
  have h' := lower_bounds j (-x)
  unfold inward
  rw [abs_le, abs_le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rw [max_eq_left hx] at h
    rw [max_eq_right (neg_nonpos.mpr hx)] at h'
    constructor <;> constructor <;> linarith
  · rw [abs_of_nonpos hx]
    rw [max_eq_right hx] at h
    rw [max_eq_left (neg_nonneg.mpr hx)] at h'
    constructor <;> constructor <;> linarith

private theorem inward_tendsto (x : ℝ) : Tendsto (fun j => inward j x) atTop (𝓝 x) := by
  have h : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  simpa only [inward,h] using (lower_tendsto x).sub (lower_tendsto (-x))

theorem simple_dominated (ξ : Noise d P) {H : Field d Ω} (hH : ξ.Predictable H) :
    ∃ S : ℕ → Field d Ω, (∀ j, ξ.SimpleField (S j)) ∧
      (∀ j z, |S j z| ≤ |H z|) ∧ (∀ j z, |H z - S j z| ≤ |H z|) ∧
      (∀ z, Tendsto (fun j => S j z) atTop (𝓝 (H z))) := by
  let D := spanningSets (base d)
  let S : ℕ → Field d Ω := fun j => (Prod.fst ⁻¹' D j).indicator (inward j ∘ H)
  have hin (j : ℕ) (z : ST d × Ω) (h : z.1 ∈ D j) : S j z = inward j (H z) :=
    indicator_of_mem (show z ∈ Prod.fst ⁻¹' D j from h) _
  have hout (j : ℕ) (z : ST d × Ω) (h : z.1 ∉ D j) : S j z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D j from h) _
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro j
    have hD : MeasurableSet (D j) := measurableSet_spanningSets _ _
    have hm : Measurable (inward j) :=
      (lower j).measurable.sub ((lower j).measurable.comp measurable_neg)
    refine ⟨(hH.comp hm).cell hD, ?_, D j, hD, (measure_spanningSets_lt_top _ j).ne, hout j⟩
    have hf := (lower j).finite_range
    refine ((Set.Finite.image2 (· - ·) hf hf).insert 0).subset ?_
    rintro _ ⟨z,rfl⟩
    by_cases hz : z.1 ∈ D j
    · rw [hin j z hz]
      exact mem_insert_of_mem _ ⟨_, mem_range_self (H z), _, mem_range_self (-H z), rfl⟩
    · rw [hout j z hz]
      exact mem_insert _ _
  · intro j z
    by_cases h : z.1 ∈ D j
    · rw [hin j z h]
      exact (inward_bounds j _).1
    · rw [hout j z h, abs_zero]
      exact abs_nonneg _
  · intro j z
    by_cases h : z.1 ∈ D j
    · rw [hin j z h]
      exact (inward_bounds j _).2
    · rw [hout j z h, sub_zero]
  · intro z
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, D i by
      rw [show (⋃ i, D i) = univ from iUnion_spanningSets (base d)]
      exact mem_univ _)
    apply (inward_tendsto (H z)).congr'
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (hin j z (spanningSets_mono hj hi)).symm

theorem integral_dominated_mean (ξ : Noise d P) {H : Field d Ω}
    (F : Field d Ω) (I : Ω → ℝ) (hp : ξ.Predictable F) (ha : ξ.admissible F)
    (hb : ∀ z, |F z| ≤ |H z|) (hi : ξ.IsIntegral F I) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ ξ.daniellMean H := by
  obtain ⟨S, hS, hs, he, ht⟩ := ξ.simple_dominated hp
  choose K hm hk using fun j => integral_exists_measurable (hS j).1 (hS j).admissible
  have hlim : TendstoInMeasure P K atTop I := by
    have hz : ∀ z, Tendsto (fun j => F z - S j z) atTop (𝓝 0) := fun z => by
      simpa using (tendsto_const_nhds (x := F z)).sub (ht z)
    have hd := dominated_limit hp ha (fun j => hp.sub (hS j).1)
      (fun j => ξ.linear hp (hS j).1 hi (hk j)) he hz
    rw [tendstoInMeasure_iff_norm] at hd ⊢
    intro ε hε
    simpa only [Pi.sub_apply, sub_zero, norm_sub_rev (I _) (K _ _)] using hd ε hε
  obtain ⟨φ,_,hφ⟩ := hlim.exists_seq_tendsto_ae
  let Y := fun j ω => min 1 ‖K (φ j) ω‖ₑ
  have hY : ∀ j, AEMeasurable (Y j) P := fun j => aemeasurable_const.min (hm _).eNorm
  calc
    _ = ∫⁻ ω, liminf (fun j => Y j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hφ] with ω hω
      exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Y j ω ∂P) atTop := lintegral_liminf_le' hY
    _ ≤ ξ.daniellMean H := liminf_le_of_frequently_le
      (Frequently.of_forall fun j => integral_mean_le (hS (φ j))
        (fun z => (hs (φ j) z).trans (hb z)) (hk (φ j)))

end LevyIntegration.Noise
