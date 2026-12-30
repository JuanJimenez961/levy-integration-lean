module

public import LevyIntegration.Source.Counts

@[expose] public section

/-! # The conditional Poisson law survives the usual augmentation -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}
    {ν : Measure ℝ} {B : Set (ST d × ℝ)}

namespace PoissonDriver

variable (D : PoissonDriver d P 𝓕 ν) [IsProbabilityMeasure P]

variable {n : ℕ} {C : Fin n → Set (ST d × ℝ)}
    {A : Set (NullMeasurableSpace Ω P)}

def hits (C : Fin n → Set (ST d × ℝ)) (k : Fin n → ℕ) :=
  {ω | ∀ i, D.N ω (C i) = (k i : ℝ≥0∞)}

omit [IsProbabilityMeasure P] in
theorem hits_measurable (hm : ∀ i, MeasurableSet (C i)) (k : Fin n → ℕ) :
    MeasurableSet (D.hits C k) := by
  unfold hits
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun ((Measure.measurable_coe (hm i)).comp D.measurable) measurable_const

theorem hits_prob (hm : ∀ i, MeasurableSet (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hs : ∀ i, ∀ z ∈ C i, (s:ℝ) < z.1.1)
    (hf : ∀ i, (base d).prod ν (C i) ≠ ∞) (k : Fin n → ℕ) :
    P (D.hits C k) = ∏ i, poissonMeasure (((base d).prod ν (C i)).toNNReal) {k i} := by
  simpa only [hits,univ_inter,measure_univ,one_mul] using
    D.future s univ MeasurableSet.univ n C hm hd hs hf k

theorem hits_later (hst : s < t) (ha : MeasurableSet[augmented 𝓕 P s] A)
    (hm : ∀ i, MeasurableSet (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hs : ∀ i, ∀ z ∈ C i, (t:ℝ) < z.1.1)
    (hf : ∀ i, (base d).prod ν (C i) ≠ ∞) (k : Fin n → ℕ) :
    P.completion (A ∩ forget P ⁻¹' D.hits C k) = P.completion A * P (D.hits C k) := by
  obtain ⟨E,hE,he⟩ := augmented_event hst ha
  have hC : (forget P ⁻¹' D.hits C k) =ᵐ[P.completion] (forget P ⁻¹' D.hits C k) :=
    ae_of_all _ fun _ => Iff.rfl
  rw [measure_congr (he.inter hC),measure_congr he,D.hits_prob hm hd hs hf]
  exact D.future t E hE n C hm hd hs hf k

theorem hits_augmented (ha : MeasurableSet[augmented 𝓕 P s] A) (hm : ∀ i, MeasurableSet (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hs : ∀ i, ∀ z ∈ C i, (s:ℝ) < z.1.1)
    (hf : ∀ i, (base d).prod ν (C i) ≠ ∞) (k : Fin n → ℕ) :
    P.completion (A ∩ forget P ⁻¹' D.hits C k) =
      P.completion A * ∏ i, poissonMeasure (((base d).prod ν (C i)).toNNReal) {k i} := by
  have := probability_completion P
  obtain ⟨u,hu,hu',ht⟩ := exists_seq_strictAnti_tendsto s
  let E := fun j i => after (u j) (C i)
  have hE : ∀ j i, MeasurableSet (E j i) := fun _ i => after_measurable _ (hm i)
  have hh : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ D.hits (E j) k ↔ ω ∈ D.hits C k := by
    filter_upwards [ae_all_iff.mpr (fun i => D.after_event hu.antitone ht (hm i) (hs i) (hf i)
      (k i))] with ω hω
    filter_upwards [eventually_all.mpr hω] with j hj
    exact forall_congr' hj
  have hh' : ∀ᵐ ω ∂P.completion, ∀ᶠ j in atTop, ω ∈ A ∩ forget P ⁻¹' D.hits (E j) k ↔
      ω ∈ A ∩ forget P ⁻¹' D.hits C k := by
    filter_upwards [(forget_preserving P).quasiMeasurePreserving.ae hh] with ω hω
    filter_upwards [hω] with j hj
    exact and_congr_right fun _ => hj
  have ha' := (augmented 𝓕 P).le s _ ha
  have hp := (forget_preserving P).measurable
  have ht₁ := prob_event_limit (fun j => ha'.inter (hp (D.hits_measurable (hE j) k)))
    (ha'.inter (hp (D.hits_measurable hm k))) hh'
  have ht₂ := prob_event_limit (fun j => D.hits_measurable (hE j) k) (D.hits_measurable hm k) hh
  rw [← D.hits_prob hm hd hs hf k]
  refine tendsto_nhds_unique ht₁ ((ENNReal.Tendsto.const_mul ht₂
    (.inr (measure_ne_top _ _))).congr ?_)
  · intro j
    exact (D.hits_later (hu' j) ha (hE j)
      (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left)
      (fun _ _ hz => hz.2) (fun i => after_finite _ (hf i)) k).symm

/-- Build the noise from a raw Poisson measure. The drift and the Lévy
conditions concern integration and are absent from the raw count law. -/
def noise (b : ℝ) [SigmaFinite ν] (h0 : ν {0} = 0) (hν : jumpMoment ν 2 1 ≠ ∞) :
    Noise d P.completion where
  isProbability := probability_completion P
  ν := ν
  b := b
  sigmaFinite := inferInstance
  noZero := h0
  levy := hν
  F := augmented 𝓕 P
  complete := inferInstance
  rightContinuous := inferInstance
  N := D.N ∘ forget P
  measurable := D.measurable.comp (forget_preserving P).measurable
  positiveTimes := (forget_preserving P).quasiMeasurePreserving.ae D.positiveTimes
  adapted s B hb hs := (D.adapted s B hb hs).comp (forget_adapted 𝓕 P s)
  future _ _ ha _ _ hm hd hs hf k := D.hits_augmented ha hm hd hs hf k

end PoissonDriver

end LevyIntegration.Source
