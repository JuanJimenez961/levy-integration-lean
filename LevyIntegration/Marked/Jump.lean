module

public import LevyIntegration.Marked.Gluing
public import LevyIntegration.Marked.Upper
public import LevyIntegration.Rules.Triangle

@[expose] public section

/-! # The canonical small and large jump split for a predictable mark -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

def clipped (R : MarkField d Ω) : MarkField d Ω := fun ω a => χ (R ω a)

def largeSum (ξ : Noise d P) (R : MarkField d Ω) (ω : Ω) :=
  ∫ a, above 0 (R ω a) ∂ξ.N ω

theorem RealPredictable.clipped (hr : ξ.RealPredictable R) :
    ξ.RealPredictable (Noise.clipped R) := hr.realtest measurable_χ

omit m in
theorem clipped_upTo (R : MarkField d Ω) (t : ℝ≥0) :
    clipped (markUpTo t R) = markUpTo t (clipped R) := by
  funext ω a
  simp only [clipped,markUpTo,indicator]
  split <;> simp [χ]

theorem chi_square_le (x : ℝ) : markSquare (χ x) ≤ cutSquare x := by
  by_cases hx : |x| ≤ 1
  · rw [cutSquare,min_eq_right ((abs_iff_enorm _).mp hx),show χ x = x from ite_eq_left hx]
    exact le_rfl
  simp [χ,hx]

theorem mark_split (x : ℝ) : above 0 x + χ x = x := by
  by_cases hx : |x| ≤ 1
  · simp [above,χ,hx,not_lt_of_ge hx]
  simp [above,χ,hx,lt_of_not_ge hx]

omit m in
theorem clipped_split (R : MarkField d Ω) : retain R 0 + clipped R = R :=
  funext fun _ => funext fun _ => mark_split _

theorem clipped_finite (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) :
    ∀ᵐ ω ∂P, ξ.markMass markSquare (clipped R) ω ≠ ∞ :=
  hf.mono fun _ h => ne_top_of_le_ne_top h (lintegral_mono fun _ => chi_square_le _)

theorem RealPredictable.largeSum (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) :
    AEMeasurable (ξ.largeSum R) P :=
  (hr.truncate 0).sample_meas ((hr.retained_integrable hf).mono fun _ h => h 0)

/-- Canonical jump integral relative to the hard truncation at one.
Subtracting two such integrals incurs the usual finite drift correction. -/
structure MarkedJump (ξ : Noise d P) (R : MarkField d Ω) (I : Ω → ℝ) : Prop where
  predictable : ξ.RealPredictable R
  finite : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞
  small : ξ.LocalCompensated (clipped R) (I - ξ.largeSum R)

theorem RealPredictable.exists_markedJump (hr : ξ.RealPredictable R)
    (hf : ∀ᵐ ω ∂P, ξ.markMass cutSquare R ω ≠ ∞) :
    ∃ I, ξ.MarkedJump R I := by
  obtain ⟨M,hM⟩ := hr.clipped.exists_localCompensated (clipped_finite hf)
  exact ⟨M + ξ.largeSum R,hr,hf,by simpa using hM⟩

theorem MarkedJump.agree (hi : ξ.MarkedJump R I) (hj : ξ.MarkedJump S J) :
    ∀ᵐ ω ∂P, R ω = S ω → I ω = J ω := by
  filter_upwards [hi.small.agree hj.small] with ω h
  intro he
  simpa only [largeSum,Pi.sub_apply,he,sub_left_inj] using h (by funext a; simp only [clipped,he])

theorem MarkedJump.unique (hi : ξ.MarkedJump R I) (hj : ξ.MarkedJump R J) :
    I =ᵐ[P] J := (hi.agree hj).mono fun _ h => h rfl

theorem MarkedJump.measurable (hi : ξ.MarkedJump R I) : AEMeasurable I P := by
  simpa using hi.small.measurable.add (hi.predictable.largeSum hi.finite)

theorem MarkedJump.congr (hi : ξ.MarkedJump R I) (he : I =ᵐ[P] J) :
    ξ.MarkedJump R J :=
  ⟨hi.predictable,hi.finite,hi.small.congr (he.sub EventuallyEq.rfl)⟩

theorem MarkedJump.cap_bound (hi : ξ.MarkedJump R I) :
    capNorm P I ≤ (ξ.markCap cutSquare R + (ξ.markCap cutSquare R) ^ (1/2:ℝ)) +
      2 * ξ.markCap cutSquare R := by
  have h : ξ.markCap markSquare (clipped R) ≤ ξ.markCap cutSquare R :=
    ξ.markCap_mono fun _ _ => chi_square_le _
  have hu := SimpleRule.expected_cap_add hi.small.measurable (ξ.largeSum R)
  rw [sub_add_cancel] at hu
  exact hu.trans (add_le_add (hi.small.cap_bound.trans
    (add_le_add h (ENNReal.rpow_le_rpow h (by norm_num)))) hi.predictable.large_cap)

def LocalMarkCondition (ξ : Noise d P) (R : MarkField d Ω) : Prop :=
  ∀ t, ∀ᵐ ω ∂P, ξ.markMass cutSquare (markUpTo t R) ω ≠ ∞

theorem LocalMarkCondition.small (hf : ξ.LocalMarkCondition R) :
    ξ.LocalMarkEnergy (clipped R) := fun t => by
  rw [← clipped_upTo]
  exact clipped_finite (hf t)

theorem largeSum_upTo (ξ : Noise d P) (R : MarkField d Ω) (t : ℝ≥0) (ω : Ω) :
    ξ.largeSum (markUpTo t R) ω = rawPath (ξ.N ω) (retain R 0 ω) t := by
  change (∫ a, retain (markUpTo t R) 0 ω a ∂ξ.N ω) = _
  rw [← markUpTo_retain,markUpTo,integral_indicator (measurable_markTime measurableSet_Ioc)]
  rfl

end LevyIntegration.Noise
