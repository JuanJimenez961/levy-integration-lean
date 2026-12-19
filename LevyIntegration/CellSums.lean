module

public import LevyIntegration.CellPartition

@[expose] public section

/-! # Integrals over a partition -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration.CellPartition

variable {d n : ℕ} {D : Set (ST d)} (C : CellPartition D n)

theorem iUnion : ⋃ i, C.cell i = D :=
  Set.Subset.antisymm (iUnion_subset C.sub) (fun y hy => mem_iUnion.mpr (C.cover y hy))

theorem sum_lintegral (f : ST d → ℝ≥0∞) :
    (∑ i, ∫⁻ y in C.cell i, f y ∂base d) = ∫⁻ y in D, f y ∂base d := by
  have h := lintegral_iUnion (μ := base d) C.meas C.disj f
  rwa [C.iUnion, tsum_fintype, eq_comm] at h

theorem sum_integral {f : ST d → ℝ} (hf : IntegrableOn f D (base d)) :
    (∑ i, ∫ y in C.cell i, f y ∂base d) = ∫ y in D, f y ∂base d := by
  have h := integral_iUnion_fintype C.meas C.disj (fun i => hf.mono_set (C.sub i))
  rwa [C.iUnion, eq_comm] at h

theorem sum_measure : (∑ i, base d (C.cell i)) = base d D := by
  have h := measure_iUnion (μ := base d) C.disj C.meas
  rwa [C.iUnion, tsum_fintype, eq_comm] at h

end LevyIntegration.CellPartition
