module

public import LevyIntegration.Integral

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LevyIntegration

/-- Lebesgue measure on the time-space window. -/
def window (d : ℕ) (S : ℝ) : Measure (ST d) :=
  (base d).restrict {z | z.1 < S}

instance (d : ℕ) (S : ℝ) : SigmaFinite (window d S) := by
  unfold window
  infer_instance

theorem window_eq (d : ℕ) (S : ℝ) :
    window d S = (volume.restrict (Ioo 0 S)).prod volume := by
  have heq : {z : ST d | z.1 < S} = Iio S ×ˢ (univ : Set (Space d)) := by
    ext z
    simp
  unfold window base
  rw [heq, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]

end LevyIntegration
