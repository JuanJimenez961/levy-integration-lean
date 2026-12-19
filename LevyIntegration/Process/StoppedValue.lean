module

public import LevyIntegration.Process.Integral

@[expose] public section

/-!
# Stopped values

An integral process with locally finite characteristic can be evaluated
at any a.s. finite stopping time, even without a deterministic time bound.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {τ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → ℝ}

omit m in
theorem upTo_stopAt_of_le {ω : Ω} {t : ℝ≥0} (ht : τ ω ≤ t) (H : Field d Ω)
    (y : ST d) : upTo t (stopAt τ H) (y,ω) = stopAt τ H (y,ω) := by
  by_cases h : 0 < y.1 ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · have he := Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp (h.2.trans ht))
    exact indicator_of_mem (show (y,ω) ∈ {z : ST d × Ω | 0 < z.1.1 ∧
      z.1.1 ≤ (t:ℝ)} from ⟨h.1,he⟩) _
  · simp only [upTo,stopAt,indicator,mem_ofPred_eq]
    split_ifs <;> grind

omit m in
private theorem cover_finite_time {ω : Ω} (h : τ ω ≠ ⊤) :
    ∃ n : ℕ, τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
  cases he : τ ω with
  | top => exact (h he).elim
  | coe t =>
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ⟨n,WithTop.coe_le_coe.mpr hn.le⟩

theorem LocallyAdmissible.stopAt_finite (ha : ξ.LocallyAdmissible H)
    (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) : ξ.admissible (Noise.stopAt τ H) := by
  have hall := ae_all_iff.mpr (fun n : ℕ => ha.stopAt τ n)
  filter_upwards [hall,hf] with ω hω h
  obtain ⟨n,hn⟩ := cover_finite_time h
  simpa only [upTo_stopAt_of_le hn] using hω n

/-- An arbitrary almost surely finite stopping time, with no deterministic bound. -/
theorem IsIntegralProcess.stoppedValue (hX : ξ.IsIntegralProcess H X) (hH : ξ.Predictable H)
    (hτ : IsStoppingTime ξ.F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.IsIntegral (stopAt τ H) (MeasureTheory.stoppedValue X τ) := by
  obtain ⟨I,hi⟩ := integral_exists (hH.stopAt hτ) (hX.locally.stopAt_finite hf)
  have hstop := hX.stopped hH hτ hr
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, τ ω ≤ ((n:ℝ≥0) : WithTop ℝ≥0) →
      stoppedProcess X τ n ω = I ω := by
    rw [ae_all_iff]
    intro n
    have hm := ξ.F.le n _ (hτ n)
    exact (ae_restrict_iff' hm).mp ((hstop n).locality hi hm
      (fun _ hω => upTo_stopAt_of_le hω H))
  refine ⟨hi.1,hi.2.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [hall,hf] with ω he hω
  obtain ⟨n,hn⟩ := cover_finite_time hω
  exact (he n hn).symm.trans (stoppedProcess_eq_of_ge hn)

theorem IsIntegralProcess.stoppedValue_of_le (hX : ξ.IsIntegralProcess H X)
    (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ)
    {T : ℝ≥0} (hbound : ∀ ω, τ ω ≤ ↑T)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.IsIntegral (stopAt τ H) (MeasureTheory.stoppedValue X τ) :=
  hX.stoppedValue hH hτ (ae_of_all _ fun ω =>
    ne_of_lt ((hbound ω).trans_lt (WithTop.coe_lt_top T))) hr

end LevyIntegration.Noise
