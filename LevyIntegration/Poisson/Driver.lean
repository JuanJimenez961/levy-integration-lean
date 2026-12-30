module

public import LevyIntegration.Poisson.Regions
public import LevyIntegration.Poisson.Superposition
public import LevyIntegration.Source.Usual

@[expose] public section

/-! # A space–time Poisson driver on its natural filtration -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source.Poisson

variable {E : Type*} [m : MeasurableSpace E] {μ : Measure E} {P : Measure (Measure E)}
    {f g : E → ℝ} {B : Set E}

variable (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]

abbrev intensity (d : ℕ) (ν : Measure ℝ) := (base d).prod ν

def past (d : ℕ) (s : ℝ≥0) := {z : ST d × ℝ | z.1.1 ≤ (s:ℝ)}

def filtration (d : ℕ) (ν : Measure ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure (ST d × ℝ))) where
  seq s := region (intensity d ν) (past d s)
  mono' _ _ h := region_mono _ fun _ hz => le_trans hz (NNReal.coe_le_coe.mpr h)
  le' _ := region_le _ _

theorem positive : ∀ᵐ M ∂law (intensity d ν), M {z | z.1.1 ≤ 0} = 0 := by
  have hb : MeasurableSet {z : ST d × ℝ | z.1.1 ≤ 0} :=
    measurableSet_le measurable_fst.fst measurable_const
  have hp : ∀ᵐ z ∂intensity d ν, 0 < z.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioi))
  apply (lintegral_eq_zero_iff (Measure.measurable_coe hb)).mp
  rw [← Measure.join_apply hb,(spec (intensity d ν)).mean]
  simpa only [ae_iff,not_lt] using hp

def driver : PoissonDriver d (law (intensity d ν)) (filtration d ν) ν where
  N := id
  measurable := measurable_id
  positiveTimes := positive d ν
  adapted _ _ hb hs := observable hb (fun z hz => hs z hz)
  future _ _ ha _ _ hm hd hs hf k :=
    (spec (intensity d ν)).conditional disjoint_compl_right ha hm hd
      (fun i z hz => not_le.mpr (hs i z hz)) hf k

end LevyIntegration.Source.Poisson
