module

public import LevyIntegration.Source.Augment
public import LevyIntegration.Source.Delay
public import LevyIntegration.Gaussian.Isonormal
import all LevyIntegration.Mixed.Coupling

@[expose] public section

/-! # Gaussian future independence after the usual augmentation -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}

open Gaussian

structure GaussianDriver (d : ℕ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) where
  samples : Ω → Test d → ℝ
  distribution : MeasurePreserving samples P (law (Test d))
  past : ∀ (s : ℝ≥0) (x : Test d), (∀ᵐ y ∂base d, (s:ℝ) < y.1 → x y = 0) →
    Measurable[𝓕 s] (fun ω => samples ω x)
  future : ∀ (s : ℝ≥0) (x : Test d), (∀ᵐ y ∂base d, y.1 ≤ (s:ℝ) → x y = 0) →
    ∀ A : Set Ω, MeasurableSet[𝓕 s] A → ∀ B : Set ℝ, MeasurableSet B →
      P (A ∩ (fun ω => samples ω x) ⁻¹' B) = P A * P ((fun ω => samples ω x) ⁻¹' B)

namespace GaussianDriver

def canonical (d : ℕ) : GaussianDriver d (law (Test d)) (filtration d) where
  samples := id
  distribution := MeasurePreserving.id _
  past _ x hx := past_measurable x hx
  future _ x hx _ ha _ hb := Gaussian.future x hx ha hb

variable (D : GaussianDriver d P 𝓕)

def op := operator (D.distribution.comp (forget_preserving P))

theorem op_ae (x : Test d) :
    D.op x =ᵐ[P.completion] fun ω => D.samples (forget P ω) x :=
  operator_ae _ x

theorem adapted (x : Test d) (hx : ∀ᵐ y ∂base d, (s:ℝ) < y.1 → x y = 0) :
    AEStronglyMeasurable[augmented 𝓕 P s] (D.op x) P.completion :=
  ⟨_,((D.past s x hx).comp (forget_adapted 𝓕 P s)).stronglyMeasurable,D.op_ae x⟩

theorem indep_later (hst : s < t) (x : Test d) (hx : ∀ᵐ y ∂base d, y.1 ≤ (t:ℝ) → x y = 0)
    (Z : NullMeasurableSpace Ω P → ℝ) (hz : Measurable[augmented 𝓕 P s] Z) :
    IndepFun Z (D.op x) P.completion := by
  refine IndepFun.congr ?_ (EventuallyEq.refl (ae P.completion) Z) (D.op_ae x).symm
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B ha hb
  obtain ⟨C,hc,he⟩ := augmented_event hst (hz ha)
  have hB : ((fun ω => D.samples (forget P ω) x) ⁻¹' B) =ᵐ[P.completion]
      ((fun ω => D.samples (forget P ω) x) ⁻¹' B) := ae_of_all _ fun _ => Iff.rfl
  rw [measure_congr (he.inter hB),measure_congr he]
  exact D.future t x hx C hc B hb

theorem indep [IsProbabilityMeasure P] (x : Test d)
    (hx : ∀ᵐ y ∂base d, y.1 ≤ (s:ℝ) → x y = 0) (Z : NullMeasurableSpace Ω P → ℝ)
    (hz : Measurable[augmented 𝓕 P s] Z) : IndepFun Z (D.op x) P.completion := by
  have := probability_completion P
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto s
  have hm := hz.mono ((augmented 𝓕 P).le s) le_rfl
  have hc := (D.op.continuous.tendsto x).comp (later_tendsto ht x hx)
  have hZ : TendstoInMeasure P.completion (fun _ : ℕ => Z) atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hm.aestronglyMeasurable)
      (ae_of_all _ fun _ => tendsto_const_nhds)
  exact Noise.MixedBasis.independent_limit (fun _ => hm.aemeasurable)
    (fun n => (Lp.memLp (D.op (later (u n) x))).aemeasurable) hm.aemeasurable
    (Lp.memLp _).aemeasurable hZ (tendstoInMeasure_of_tendsto_Lp hc)
    (fun n => D.indep_later (hu n) _ (later_support _ _) Z hz)

def isonormal (ξ : Noise d P.completion) (he : ξ.F = augmented 𝓕 P) : ξ.Isonormal where
  W := D.op.toLinearMap
  law x := operator_law _ x
  past s x hx := by
    rw [he]
    exact D.adapted x hx
  future s x hx Z hz := by
    have : IsProbabilityMeasure P := ⟨ξ.isProbability.measure_univ⟩
    rw [he] at hz
    exact D.indep x hx Z hz

end GaussianDriver

end LevyIntegration.Source
