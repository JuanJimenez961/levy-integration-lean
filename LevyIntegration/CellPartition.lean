module

public import LevyIntegration.BasicTheory

@[expose] public section

/-! # Finite partitions of a space-time set -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace LevyIntegration

/-- A measurable partition with a finite index type. -/
structure CellPartition {d : ℕ} (D : Set (ST d)) (n : ℕ) where
  cell : Fin n → Set (ST d)
  meas : ∀ i, MeasurableSet (cell i)
  disj : Pairwise (fun i j => Disjoint (cell i) (cell j))
  cover : ∀ y ∈ D, ∃ i, y ∈ cell i
  sub : ∀ i, cell i ⊆ D

end LevyIntegration
