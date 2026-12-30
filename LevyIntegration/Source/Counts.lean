module

public import LevyIntegration.Source.Discrete

@[expose] public section

/-! # Poisson drivers before completion and right continuity -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}
    {ν : Measure ℝ} {B : Set (ST d × ℝ)}

structure PoissonDriver (d : ℕ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (ν : Measure ℝ) where
  N : Ω → Measure (ST d × ℝ)
  measurable : Measurable N
  positiveTimes : ∀ᵐ ω ∂P, N ω {z | z.1.1 ≤ 0} = 0
  adapted : ∀ (s : ℝ≥0) (B : Set (ST d × ℝ)), MeasurableSet B →
    (∀ z ∈ B, z.1.1 ≤ (s : ℝ)) → Measurable[𝓕 s] (fun ω => N ω B)
  future : ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 s] A →
    ∀ (n : ℕ) (B : Fin n → Set (ST d × ℝ)), (∀ i, MeasurableSet (B i)) →
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i, ∀ z ∈ B i, (s : ℝ) < z.1.1) →
    (∀ i, (base d).prod ν (B i) ≠ ∞) →
    ∀ k : Fin n → ℕ,
      P (A ∩ {ω | ∀ i, N ω (B i) = (k i : ℝ≥0∞)}) =
        P A * ∏ i, poissonMeasure (((base d).prod ν (B i)).toNNReal) {k i}

namespace PoissonDriver

def ofNoise (ξ : Noise d P) : PoissonDriver d P ξ.F ξ.ν where
  N := ξ.N
  measurable := ξ.measurable
  positiveTimes := ξ.positiveTimes
  adapted := ξ.adapted
  future := ξ.future

variable (D : PoissonDriver d P 𝓕 ν) [IsProbabilityMeasure P]

theorem ae_count (hb : MeasurableSet B) (hs : ∀ z ∈ B, (s:ℝ) < z.1.1)
    (hf : (base d).prod ν B ≠ ∞) : ∀ᵐ ω ∂P, ∃ k : ℕ, D.N ω B = k := by
  apply ae_nat_count (r := ((base d).prod ν B).toNNReal) ((Measure.measurable_coe hb).comp D.measurable)
  intro k
  simpa only [Function.comp_apply,univ_inter,measure_univ,one_mul,Fin.forall_fin_one,Fin.prod_univ_one] using
    D.future s univ MeasurableSet.univ 1 (fun _ => B) (fun _ => hb)
      (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => hs) (fun _ => hf) (fun _ => k)

def after (t : ℝ≥0) (B : Set (ST d × ℝ)) := B ∩ {z | (t:ℝ) < z.1.1}

theorem after_measurable (t : ℝ≥0) (hb : MeasurableSet B) : MeasurableSet (after t B) :=
  hb.inter (measurableSet_lt measurable_const measurable_fst.fst)

theorem after_finite (t : ℝ≥0) (hf : (base d).prod ν B ≠ ∞) :
    (base d).prod ν (after t B) ≠ ∞ :=
  ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hf))

theorem after_event {u : ℕ → ℝ≥0} (ha : Antitone u) (ht : Tendsto u atTop (𝓝 s))
    (hb : MeasurableSet B) (hs : ∀ z ∈ B, (s:ℝ) < z.1.1)
    (hf : (base d).prod ν B ≠ ∞) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, D.N ω (after (u n) B) = k ↔ D.N ω B = k := by
  have hm : Monotone (fun n => after (u n) B) :=
    fun _ _ h _ hz => ⟨hz.1,lt_of_le_of_lt (NNReal.coe_le_coe.mpr (ha h)) hz.2⟩
  have he : (⋃ n, after (u n) B) = B := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun z hz => ?_
    obtain ⟨n,hn⟩ := ((NNReal.continuous_coe.tendsto s |>.comp ht).eventually
      (gt_mem_nhds (hs z hz))).exists
    exact mem_iUnion.mpr ⟨n,hz,hn⟩
  filter_upwards [ae_all_iff.mpr (fun n => D.ae_count (s := u n)
    (after_measurable _ hb) (fun _ hz => hz.2) (after_finite _ hf))] with ω hω
  have h := tendsto_measure_iUnion_atTop (μ := D.N ω) hm
  rw [he] at h
  exact count_eventually hω (fun _ => measure_mono inter_subset_left) h k

end PoissonDriver

end LevyIntegration.Source
