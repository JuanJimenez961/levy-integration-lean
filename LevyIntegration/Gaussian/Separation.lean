module

public import LevyIntegration.Gaussian.MixedSign
public import LevyIntegration.JumpMean
import all LevyIntegration.OnePerCell

@[expose] public section

/-! # Separating the Gaussian energy from the jump component

At a fixed cutoff, discard the few cells hit by retained points. On
all other cells the jump component consists only of the cutoff error
and the drift. The bound keeps the Gaussian squares on discarded cells
as an explicit error, to be removed by refining the partition.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H : Field d Ω}
    {n : ℕ} {D : Set (ST d)} {σ : ℝ}

def separationFactor (σ : ℝ) : ℝ≥0∞ := (1 + ‖σ⁻¹‖ₑ ^ 2) * 4

theorem separationFactor_finite (σ : ℝ) : separationFactor σ ≠ ∞ := by
  unfold separationFactor
  finiteness

private theorem clean_squares (hσ : σ ≠ 0) (X A J Y R : Fin n → ℝ)
    (he : ∀ i, J i = 0 ∨ R i = Y i) :
    min 1 (∑ i, ‖Y i‖ₑ ^ (2:ℕ)) ≤
      separationFactor σ * (min 1 (∑ i, ‖X i + σ * Y i‖ₑ ^ (2:ℕ)) +
        (∑ i, ‖A i - X i‖ₑ ^ (2:ℕ)) + (∑ i, ‖A i - J i‖ₑ ^ (2:ℕ))) +
      (∑ i, ‖R i‖ₑ ^ (2:ℕ)) := by
  let c := 1 + ‖σ⁻¹‖ₑ ^ (2:ℕ)
  have hc : 1 ≤ c := le_self_add
  let Q := fun i => J i + σ * Y i
  have hp := cap_partition_le (fun i => X i + σ * Y i) (fun i => A i + σ * Y i) Q
  simp only [Q,add_sub_add_right_eq_sub] at hp
  have hle : min 1 (∑ i, ‖Y i‖ₑ ^ (2:ℕ)) ≤
      c * min 1 (∑ i, min 1 (‖Q i‖ₑ ^ (2:ℕ))) + ∑ i, ‖R i‖ₑ ^ (2:ℕ) := by
    rcases le_total 1 (∑ i, min 1 (‖Q i‖ₑ ^ (2:ℕ))) with h|h
    · rw [min_eq_left h,mul_one]
      exact (min_le_left _ _).trans (hc.trans le_self_add)
    rw [min_eq_right h]
    by_cases hn : ∀ i, ‖Q i‖ₑ ^ (2:ℕ) ≤ 1
    · simp only [fun i => min_eq_right (hn i),Finset.mul_sum,← Finset.sum_add_distrib]
      refine (min_le_right _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rcases he i with hi|hi
      · have eq : Y i = σ⁻¹ * Q i := by simp [Q,hi,hσ]
        calc
          _ = ‖σ⁻¹ * Q i‖ₑ ^ (2:ℕ) := congrArg (fun z : ℝ => ‖z‖ₑ ^ (2:ℕ)) eq
          _ ≤ _ := by
            rw [eNorm_mul,mul_pow]
            exact (mul_le_mul' (show ‖σ⁻¹‖ₑ ^ (2:ℕ) ≤ c from le_add_self) le_rfl).trans le_self_add
      · rw [hi]
        exact le_add_self
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hl := Finset.single_le_sum (f := fun r => min 1 (‖Q r‖ₑ ^ (2:ℕ)))
      (fun _ _ => zero_le) (Finset.mem_univ i)
    rw [min_eq_left hi.le] at hl
    exact (min_le_left _ _).trans ((hl.trans (le_mul_of_one_le_left' hc)).trans le_self_add)
  refine hle.trans (add_le_add ?_ le_rfl)
  rw [separationFactor,mul_assoc]
  refine mul_le_mul' le_rfl (hp.trans (mul_le_mul' le_rfl (add_le_add (add_le_add ?_ le_rfl) le_rfl)))
  exact min_le_min le_rfl (Finset.sum_le_sum fun _ _ => min_le_right _ _)

private theorem point_probability {A : Set (Mark d)} (hA : MeasurableSet A)
    (hf : ξ.intensity A ≠ ∞) : P {ω | 1 ≤ ξ.N ω A} ≤ ξ.intensity A := by
  let _ := ξ.isProbability
  let S := {a : Mark d | a.1.1 ≤ 0}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.comp measurable_fst)
    measurable_const
  have hle : ξ.intensity (A \ S) ≤ ξ.intensity A := measure_mono sdiff_subset
  have he := ξ.mean_count 0 (A := univ) MeasurableSet.univ (hA.diff hS)
    (fun _ h => lt_of_not_ge h.2) (ne_top_of_le_ne_top hf hle)
  rw [Measure.restrict_univ,measure_univ,one_mul] at he
  have hm : Measurable (fun ω => ξ.N ω A) := (Measure.measurable_coe hA).comp ξ.measurable
  refine le_trans ?_ (he.le.trans hle)
  have hs : MeasurableSet {ω | 1 ≤ ξ.N ω A} := measurableSet_le measurable_const hm
  rw [← lintegral_indicator_one hs]
  apply lintegral_mono_ae
  filter_upwards [ξ.positiveTimes] with ω hω
  rw [measure_sdiff_null (show ξ.N ω S = 0 from hω)]
  by_cases h : 1 ≤ ξ.N ω A
  · rw [indicator_of_mem (show ω ∈ {ω | 1 ≤ ξ.N ω A} from h)]
    exact h
  · rw [indicator_of_notMem (show ω ∉ {ω | 1 ≤ ξ.N ω A} from h)]
    exact zero_le

/-- At fixed cutoff, nonzero raw values are supported on events with
probability bounded by a constant times the size of each cell. -/
theorem rare_events (hs : ξ.SimpleField H) (m : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ U : Set (ST d), MeasurableSet U → base d U ≠ ∞ →
      ∃ A : Set Ω, MeasurableSet A ∧ P A ≤ base d U * M ∧
      ∀ᵐ ω ∂P, ω ∉ A → (∫ a, retain (jump ((Prod.fst ⁻¹' U).indicator H)) m ω a ∂ξ.N ω) = 0 := by
  let _ := ξ.sigmaFinite
  obtain ⟨B,hb,hf,hz⟩ := possible_marks hs m
  refine ⟨ξ.ν B,hf,fun U hu hu' =>
    ⟨{ω | 1 ≤ ξ.N ω (U ×ˢ B)},measurableSet_le measurable_const
      ((Measure.measurable_coe (hu.prod hb)).comp ξ.measurable),?_,?_⟩⟩
  · rw [← Measure.prod_prod]
    exact point_probability (hu.prod hb) (by
      rw [intensity,Measure.prod_prod]
      exact ENNReal.mul_ne_top hu' hf)
  filter_upwards [ξ.ae_null_of_lt_one] with ω h
  intro hn
  have h0 := h (U ×ˢ B) (lt_of_not_ge hn)
  apply integral_eq_zero_of_ae
  filter_upwards [ae_iff.mpr (show ξ.N ω {a | ¬a ∉ U ×ˢ B} = 0 by simp only [not_not,ofPred_mem_eq,h0])] with a ha
  by_cases hy : a.1 ∈ U
  · have hx : (a.1,ω) ∈ Prod.fst ⁻¹' U := hy
    simp only [retain,jump,indicator_of_mem hx]
    exact hz _ _ (fun h' => ha ⟨hy,h'⟩)
  · have hx : (a.1,ω) ∉ Prod.fst ⁻¹' U := hy
    simp [retain,jump,indicator_of_notMem hx,above]

theorem separated_cell_bound (hσ : σ ≠ 0) (hs : ξ.SimpleField H) (C : CellPartition D n)
    (m : ℕ) {δ : ℝ≥0∞}
    (hd : ∀ ω, (∑ i, ‖ξ.approx ((Prod.fst ⁻¹' C.cell i).indicator H) m ω -
      (∫ a, retain (jump ((Prod.fst ⁻¹' C.cell i).indicator H)) m ω a ∂ξ.N ω)‖ₑ ^ (2:ℕ)) ≤ δ)
    {A : Fin n → Set Ω} (ha : ∀ i, MeasurableSet (A i))
    (hz : ∀ i, ∀ᵐ ω ∂P, ω ∉ A i →
      (∫ a, retain (jump ((Prod.fst ⁻¹' C.cell i).indicator H)) m ω a ∂ξ.N ω) = 0)
    {Y : Fin n → Ω → ℝ}
    (hy : ∀ i, W.Integral ((Prod.fst ⁻¹' C.cell i).indicator H) (Y i)) :
    (∫⁻ ω, min 1 (∑ i, ‖Y i ω‖ₑ ^ (2:ℕ)) ∂P) ≤
      separationFactor σ * (100 * (W.mixedRule σ).mean H + ξ.errorMass H m + δ) +
        ∑ i, ∫⁻ ω in A i, ‖Y i ω‖ₑ ^ (2:ℕ) ∂P := by
  let _ := ξ.isProbability
  let F := fun i => (Prod.fst ⁻¹' C.cell i).indicator H
  have hF : ∀ i, ξ.SimpleField (F i) := fun i => hs.cell (C.meas i)
  choose X hm hx using fun i => integral_exists_measurable (hF i).1 (hF i).admissible
  let T := fun ω => min 1 (∑ i, ‖X i ω + σ * Y i ω‖ₑ ^ (2:ℕ))
  let E := fun ω => ∑ i, ‖ξ.approx (F i) m ω - X i ω‖ₑ ^ (2:ℕ)
  let R := fun i => (A i).indicator (Y i)
  have hy' i := (hy i).memLp.aestronglyMeasurable.aemeasurable
  have ht : AEMeasurable T P := aemeasurable_const.min (Finset.aemeasurable_fun_sum _
    (fun i _ => ((hm i).add (aemeasurable_const.mul (hy' i))).eNorm.pow_const _))
  have hr i : AEMeasurable (fun ω => ‖R i ω‖ₑ ^ (2:ℕ)) P :=
    ((hy' i).indicator (ha i)).eNorm.pow_const _
  calc
    _ ≤ ∫⁻ ω, separationFactor σ * (T ω + E ω + δ) + ∑ i, ‖R i ω‖ₑ ^ (2:ℕ) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_all_iff.mpr hz] with ω hω
      let J i := ∫ a, retain (jump (F i)) m ω a ∂ξ.N ω
      refine (clean_squares hσ (fun i => X i ω) (fun i => ξ.approx (F i) m ω) J
        (fun i => Y i ω) (fun i => R i ω) ?_).trans
        (add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl (hd ω))) le_rfl)
      intro i
      by_cases he : ω ∈ A i
      · exact .inr (indicator_of_mem he _)
      · exact .inl (hω i he)
    _ ≤ _ := by
      rw [lintegral_add_right' _ (Finset.aemeasurable_fun_sum _ (fun i _ => hr i)),
        lintegral_const_mul' _ _ (separationFactor_finite σ),
        lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_add_left' ht,lintegral_finsetSum' _ (fun i _ => hr i)]
      refine add_le_add (mul_le_mul' le_rfl (add_le_add (add_le_add
        (mixed_cell_mean_le σ C hs X Y hx hy) (hs.cell_error C X hm hx m)) le_rfl)) ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← lintegral_indicator (ha i)]
      refine lintegral_mono fun ω => ?_
      by_cases hw : ω ∈ A i <;> simp [R,hw]

end LevyIntegration.Noise.GaussianWhite
