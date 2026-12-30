module

public import LevyIntegration.SpatialDaniell.Simple
import all LevyIntegration.DominatedMean

@[expose] public section

/-! # Inward approximation with simultaneous support and rate cutoffs -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

def Test (T : Transport d μ) (B : ξ.KernelModel) (S : Integrand E Ω) : Prop :=
  Simple μ ξ S ∧ B.Admissible (T.pull S)

open KernelModel

theorem test_of_bound (h : T.Represents B C p) (hs : Simple μ ξ H)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hb : ∀ q, H q ≠ 0 → C.rate (p q) 1 ≤ c) : T.Test B H := by
  obtain ⟨_,hr,D,hm,hf,hz⟩ := T.pull_simple hs
  let L := 1 + hr.toFinset.sup (fun x => ‖x‖ₑ)
  have ht : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ne_of_lt
    ((Finset.sup_lt_iff bot_lt_top).mpr fun _ _ => eNorm_lt_top)⟩
  refine ⟨hs,ae_of_all _ fun ω => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (scaleBound_finite ht) hc) hf) ?_⟩
  rw [← lintegral_indicator_const hm]
  refine lintegral_mono fun y => ?_
  by_cases he : T.pull H (y,ω) = 0
  · simp [he]
  have hy : y ∈ T.domain := by_contra fun hn => he (T.pull_outside H hn ω)
  have hd : y ∈ D := by_contra fun hn => he (hz (y,ω) hn)
  have hx : ‖T.pull H (y,ω)‖ₑ ≤ L :=
    (Finset.le_sup (f := fun x => ‖x‖ₑ) (hr.mem_toFinset.mpr (mem_range_self (y,ω)))).trans
      le_add_self
  have hu : B.rate (y,ω) 1 ≤ c := by
    rw [h.rate y hy]
    rw [T.pull_inside H hy] at he
    exact hb _ he
  rw [indicator_of_mem hd]
  have hv := B.rate_scale (y,ω) le_self_add ht hx 1
  rw [mul_one] at hv
  exact hv.trans (mul_le_mul_right hu _)

theorem rate_one_measurable (h : T.Represents B C p) :
    Measurable[predictableSpace ξ E] (fun q => C.rate (p q) 1) := by
  change Measurable[predictableSpace ξ E] (uncurry C.rate ∘ fun q => (p q,1))
  exact C.rate_measurable.comp (h.predictable.prodMk measurable_const)

theorem approximation [SigmaFinite μ] (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] H) :
    ∃ S : ℕ → Integrand E Ω, (∀ n, T.Test B (S n)) ∧
      (∀ n q, |S n q| ≤ |H q|) ∧ (∀ n q, |H q - S n q| ≤ |H q|) ∧
      (∀ q, Tendsto (fun n => S n q) atTop (𝓝 (H q))) := by
  let D := spanningSets μ
  let A := fun n : ℕ => {q : (ℝ × E) × Ω | q.1 ∈ D n ∧ C.rate (p q) 1 ≤ n}
  let S := fun n => (A n).indicator (inward n ∘ H)
  refine ⟨S,fun n => ?_,fun n q => ?_,fun n q => ?_,fun q => ?_⟩
  · have hm : MeasurableSet (D n) := measurableSet_spanningSets μ _
    have ha : MeasurableSet[predictableSpace ξ E] (A n) :=
      (point_predictable ξ hm).inter (measurableSet_le (rate_one_measurable h) measurable_const)
    have hi : Measurable (inward n) :=
      (lower n).measurable.sub ((lower n).measurable.comp measurable_neg)
    refine test_of_bound h ⟨(hi.comp hp).indicator ha,?_,D n,hm,
      (measure_spanningSets_lt_top μ n).ne,?_⟩ (ENNReal.natCast_ne_top n) ?_
    · have hf := (lower n).finite_range
      refine ((Set.Finite.image2 (· - ·) hf hf).insert 0).subset ?_
      rintro _ ⟨q,rfl⟩
      unfold S
      by_cases hq : q ∈ A n
      · rw [indicator_of_mem hq]
        exact mem_insert_of_mem _ ⟨_,mem_range_self (H q),_,mem_range_self (-H q),rfl⟩
      rw [indicator_of_notMem hq]
      exact mem_insert _ _
    · exact fun q hq => indicator_of_notMem (show q ∉ A n from fun he => hq he.1) _
    intro q hq
    exact (show q ∈ A n from by_contra fun he => hq (indicator_of_notMem he _)).2
  · by_cases hq : q ∈ A n
    · rw [show S n q = inward n (H q) from indicator_of_mem hq _]
      exact (inward_bounds n (H q)).1
    simp [S,hq]
  · by_cases hq : q ∈ A n
    · rw [show S n q = inward n (H q) from indicator_of_mem hq _]
      exact (inward_bounds n (H q)).2
    simp [S,hq]
  apply (inward_tendsto (H q)).congr'
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show q.1 ∈ ⋃ n, D n from iUnion_spanningSets μ ▸ mem_univ _)
  obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (C.rate_finite (p q) 1)
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n hn hn'
  have hq : q ∈ A n :=
    ⟨monotone_spanningSets μ hn hi,hj.le.trans (Nat.cast_le.mpr hn')⟩
  exact (indicator_of_mem hq (inward n ∘ H)).symm

end Transport
end Spatial
end LevyIntegration
