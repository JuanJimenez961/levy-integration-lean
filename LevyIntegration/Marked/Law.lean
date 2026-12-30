module

public import LevyIntegration.Marked.Deterministic
import all LevyIntegration.Law.Deterministic

@[expose] public section

/-! # Characteristic exponent of a deterministic mark transformation -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
variable {g : Mark d → ℝ} {s : ℝ≥0}

theorem MarkedJump.phase_deterministic (hi : ξ.MarkedJump (fun _ => g) I)
    (hg : Measurable g) (c u : ℝ) :
    (∫ ω, phase u (c + I ω) ∂P) =
      Complex.exp (↑(c*u) * Complex.I + ∫ z, jumpTerm u (g z) ∂ξ.intensity) := by
  let _ := ξ.isProbability
  obtain ⟨ω,hω⟩ := hi.finite.exists
  have hfin : (∫⁻ z, (min 1 ‖g z‖ₑ) ^ (2:ℝ) ∂ξ.intensity) ≠ ∞ := hω
  have he (n) : (∫ ω, phase u (c + ξ.markApprox g n ω) ∂P) =
      Complex.exp (↑(c*u) * Complex.I + ∫ z in activeMarks g n, jumpTerm u (g z) ∂ξ.intensity) := by
    have hm := activeMarks_measurable hg n
    have hab : (fun z => above n (g z)) = (activeMarks g n).indicator g := by
      funext z
      simp [activeMarks,above,indicator]
    have hχ : (fun z => χ (above n (g z))) = (activeMarks g n).indicator (χ ∘ g) := by
      funext z
      by_cases hz : z ∈ activeMarks g n
      · rw [show above n (g z) = _ from congrFun hab z,indicator_of_mem hz,indicator_of_mem hz]
        rfl
      rw [show above n (g z) = _ from congrFun hab z,indicator_of_notMem hz,indicator_of_notMem hz]
      simp [χ]
    have ha : ∀ᵐ ω ∂P, IntegrableOn g (activeMarks g n) (ξ.N ω) := by
      filter_upwards [hi.predictable.retained_integrable hi.finite] with ω hω
      rw [← integrable_indicator_iff hm,← hab]
      exact hω n
    rw [← ξ.phase_centered_window hm (activeMarks_finite hg hfin n) hg ha]
    apply integral_congr_ae
    filter_upwards with ω
    rw [markApprox,hχ,hab,integral_indicator hm,integral_indicator hm,← add_sub_assoc]
    rfl
  obtain ⟨k,hk,ht⟩ := hi.cutoff
  have hm n : Measurable (ξ.markApprox g n) :=
    (hi.approx_measurable (s := 0) hg (fun _ h h' => (h.not_ge h').elim) n).mono
      (ξ.futurePoints_le _) le_rfl
  have hl := phase_limit (X := fun n ω => c + ξ.markApprox g (k n) ω)
    (fun n => ((hm _).const_add _).aemeasurable) (ht.mono fun _ h => h.const_add c) u
  refine tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n => he (k n))) ?_
  exact (Complex.continuous_exp.tendsto _).comp
    (tendsto_const_nhds.add ((jumpTerm_limit hg hfin u).comp hk.tendsto_atTop))

end LevyIntegration.Noise
