module

public import LevyIntegration.DaniellCalculus.Positive
public import LevyIntegration.Characteristics.Variation

@[expose] public section

/-! # Continuous bracket processes for the full time axis -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {ι : Type*} {V : Ω → ℝ → ι → ℝ} {B E : Ω → Bracket ι} {a b : ℝ}

namespace Bracket

def entry (B : Bracket ι) (i j : ι) (t : ℝ) :=
  ∫ s in Ioc 0 t, B.density i j s ∂B.clock

def process (B : Ω → Bracket ι) (i j : ι) (t : ℝ≥0) (ω : Ω) :=
  (B ω).entry i j t

@[simp] theorem entry_zero (B : Bracket ι) (i j : ι) : B.entry i j 0 = 0 := by
  simp [entry]

theorem entry_continuous (B : Bracket ι) (i j : ι) : Continuous (B.entry i j) := by
  let _ := B.atomless
  exact Exponential.primitive_continuous fun T _ => (B.integrable i j T).mono_set Ioc_subset_Icc_self

omit [MeasurableSpace Ω] in
theorem continuous (B : Ω → Bracket ι) (i j : ι) (ω : Ω) :
    Continuous (fun t => process B i j t ω) :=
  ((B ω).entry_continuous i j).comp NNReal.continuous_coe

omit [MeasurableSpace Ω] in
theorem variation (B : Ω → Bracket ι) (i j : ι) (ω : Ω) (T : ℝ≥0) :
    BoundedVariationOn (fun t => process B i j t ω) (Icc 0 T) := by
  let μ := (B ω).clock.restrict (Icc 0 (T:ℝ))
  let g := (B ω).density i j
  have hi : Integrable g μ := (B ω).integrable i j _
  have heq : EqOn (fun t => process B i j t ω)
      (fun t : ℝ≥0 => cumulative id μ g t) (Icc 0 T) := by
    intro t ht
    dsimp only [process,entry,cumulative,μ,g]
    rw [preimage_id,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
      ((Ioc_subset_Ioc le_rfl (NNReal.coe_le_coe.mpr ht.2)).trans Ioc_subset_Icc_self)]
  rw [BoundedVariationOn,eVariationOn.congr heq]
  exact ((Noise.cumulative_variation measurable_id hi T).trans_lt ENNReal.ofReal_lt_top).ne

/-- All grid horizons use restrictions of a single matrix of measures. -/
def Represents [Fintype ι] (B : Ω → Bracket ι) (P : Measure Ω) (V : Ω → ℝ → ι → ℝ) : Prop :=
  ∀ T, 0 < T → RawCovariationInMeasure P V (fun ω => (B ω).restrict T)

variable [Fintype ι]

theorem Represents.positive (h : Represents B P V) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      PositiveMatrix (fun i j => (B ω).entry i j b - (B ω).entry i j a) := by
  have hp (n : ℕ) : ∀ᵐ ω ∂P, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ n+1 →
      PositiveMatrix (fun i j => (B ω).entry i j b - (B ω).entry i j a) := by
    obtain ⟨k,hk,hl⟩ := (h (n+1) (by positivity)).extract strictMono_id
    filter_upwards [hl] with ω hω
    exact fun _ _ => hω.positive_increment (strictMono_id.comp hk)
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  intro a b ha hab
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact hω n a b ha hab (by linarith)

theorem Represents.unique (h : Represents B P V) (g : Represents E P V) :
    ∀ᵐ ω ∂P, ∀ i j, (B ω).entry i j = (E ω).entry i j := by
  have hp (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → t ≤ n+1 → ∀ i j,
      (B ω).entry i j t = (E ω).entry i j t := by
    obtain ⟨k,hk,h₁⟩ := (h (n+1) (by positivity)).extract strictMono_id
    obtain ⟨l,hl,h₂⟩ := (g (n+1) (by positivity)).extract hk
    filter_upwards [h₁,h₂] with ω hω gω
    intro t ht hn i j
    have hlim := tendsto_nhds_unique
      ((hω.small_limit (strictMono_id.comp hk) le_rfl ht hn 0 i j).comp hl.tendsto_atTop)
      (gω.small_limit (hk.comp hl) le_rfl ht hn 0 i j)
    simpa only [trimmedEntry,restrict,ContinuousBracket.entry,Ioc_self,Measure.restrict_empty,
      integral_zero_measure,sub_zero,sub_left_inj,add_left_inj,entry] using hlim
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  intro i j
  funext t
  rcases le_total 0 t with ht|ht
  · obtain ⟨n,hn⟩ := exists_nat_gt t
    exact hω n t ht (by linarith) i j
  simp [entry,Ioc_eq_empty_of_le ht]

end Bracket

end LevyIntegration.Ito
