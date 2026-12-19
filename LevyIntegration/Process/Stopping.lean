module

public import LevyIntegration.Daniell
public import Mathlib.Probability.Process.Stopping

@[expose] public section

/-!
# Time-indexed integrals and locality

An integral process for H is a choice of one representative of the integral
on (0,t] at each t. The first results require only admissibility on every
bounded time interval. All comparisons of representatives are almost sure.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {I J : Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}

/-- Time restriction, with the right endpoint included. -/
def upTo (t : ℝ≥0) (H : Field d Ω) : Field d Ω :=
  {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (t : ℝ)}.indicator H

theorem Predictable.upTo (hH : ξ.Predictable H) (t : ℝ≥0) :
    ξ.Predictable (Noise.upTo t H) := by
  refine ⟨hH.measurable.indicator ?_, ?_⟩
  · exact (measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_fst.fst measurable_const)
  · have h := (measurable_coe_nnreal_real.comp ξ.predictable_time)
    have hm := (measurableSet_lt (measurable_const (a := (0:ℝ))) h).inter
      (measurableSet_le h (measurable_const (a := (t:ℝ))))
    exact hH.predictable.indicator (hm.preimage measurable_fst)

/-- Local in time. No condition on the total characteristic at infinity. -/
def LocallyAdmissible (ξ : Noise d P) (H : Field d Ω) : Prop :=
  ∀ t, ξ.admissible (upTo t H)

omit [MeasurableSpace Ω] in
theorem abs_indicator_le (S : Set (ST d × Ω)) (H : Field d Ω) (z : ST d × Ω) :
    |S.indicator H z| ≤ |H z| := by
  by_cases hz : z ∈ S <;> simp [hz]

theorem admissible.locally (ha : ξ.admissible H) : ξ.LocallyAdmissible H :=
  fun _ => ξ.admissible_mono ha (abs_indicator_le _ _)

/-- Integral of H over (0,t] for each deterministic t. -/
def IsIntegralProcess (ξ : Noise d P) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t, ξ.IsIntegral (upTo t H) (X t)

theorem integral_process_exists (hH : ξ.Predictable H) (ha : ξ.LocallyAdmissible H) :
    ∃ X, ξ.IsIntegralProcess H X := by
  choose X hX using fun t => integral_exists (hH.upTo t) (ha t)
  exact ⟨X,hX⟩

theorem IsIntegralProcess.locally (hX : ξ.IsIntegralProcess H X) : ξ.LocallyAdmissible H :=
  fun t => (hX t).1

theorem IsIntegralProcess.unique (hX : ξ.IsIntegralProcess H X) (hY : ξ.IsIntegralProcess H Y)
    (t : ℝ≥0) : X t =ᵐ[P] Y t := by
  let _ := ξ.isProbability
  exact tendstoInMeasure_ae_unique (hX t).2 (hY t).2

/-- On any measurable event where the sample integrands agree everywhere,
the integrals coincide. The event need not belong to the initial σ-algebra. -/
theorem IsIntegral.locality (hi : ξ.IsIntegral H I) (hj : ξ.IsIntegral G J)
    {A : Set Ω} (hA : MeasurableSet A) (he : ∀ ω ∈ A, ∀ y, H (y,ω) = G (y,ω)) :
    I =ᵐ[P.restrict A] J := by
  let _ := ξ.isProbability
  have res {F : ℕ → Ω → ℝ} {Z : Ω → ℝ} (h : TendstoInMeasure P F atTop Z) :
      TendstoInMeasure (P.restrict A) F atTop Z := by
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) (fun _ => Measure.restrict_le_self _)
  have he' : ∀ n, ξ.approx H n =ᵐ[P.restrict A] ξ.approx G n := by
    intro n
    filter_upwards [ae_restrict_mem hA] with ω hω
    simp only [approx, he ω hω]
  exact tendstoInMeasure_ae_unique ((res hi.2).congr he' (EventuallyEq.refl _ _)) (res hj.2)

end LevyIntegration.Noise
