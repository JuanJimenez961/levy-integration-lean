module

public import LevyIntegration.Marked.Reverse

@[expose] public section

/-! # Continuity bounds for raw and compensated Poisson sums -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}

/-- Probability metric at the origin, using the bounded absolute value. -/
def capNorm (P : Measure Ω) (I : Ω → ℝ) := ∫⁻ ω, min 1 ‖I ω‖ₑ ∂P

def markCap (ξ : Noise d P) (w : ℝ → ℝ≥0∞) (R : MarkField d Ω) :=
  ∫⁻ ω, min 1 (ξ.markMass w R ω) ∂P

theorem markCap_mono {v : ℝ → ℝ≥0∞} (ξ : Noise d P)
    (h : ∀ ω a, w (R ω a) ≤ v (S ω a)) :
    ξ.markCap w R ≤ ξ.markCap v S :=
  lintegral_mono fun ω => min_le_min le_rfl (lintegral_mono (h ω))

theorem RealPredictable.clip_cap (hr : ξ.RealPredictable R)
    (hw : Measurable w)
    (he : ∀ᵐ ω ∂P, ξ.markMass w R ω ≤ 1 → I ω = J ω) :
    capNorm P I ≤ ξ.markCap w R + capNorm P J := by
  unfold capNorm markCap
  rw [← lintegral_add_left (measurable_const.min (hr.markMass hw))]
  refine lintegral_mono_ae (he.mono fun ω h => ?_)
  by_cases hω : ξ.markMass w R ω ≤ 1
  · rw [h hω]
    exact le_add_self
  rw [min_eq_left (le_of_not_ge hω)]
  exact (min_le_left _ _).trans le_self_add

theorem LocalCompensated.cap_bound (hi : ξ.LocalCompensated R I) :
    capNorm P I ≤ ξ.markCap markSquare R + (ξ.markCap markSquare R) ^ (1/2:ℝ) := by
  let _ := ξ.isProbability
  have hp := hi.predictable
  have hq := hp.markClip markSquare_meas markSquare_zero 1
  have h₂ := hp.markClip_finite markSquare_meas markSquare_zero 1
  obtain ⟨J,hj⟩ := exists_compensated hq h₂
  have he : ∀ᵐ ω ∂P, ξ.markMass markSquare R ω ≤ 1 → I ω = J ω := by
    filter_upwards [hi.agree (hj.localCompensated hq h₂)] with ω h hh
    exact h (hp.markClip_eq markSquare_meas (n := 1) (by simpa using hh)).symm
  refine (hp.clip_cap markSquare_meas he).trans (add_le_add le_rfl ?_)
  calc
    capNorm P J ≤ eLpNorm J 1 P := by
      rw [eLpNorm_one_eq_lintegral_eNorm hj.1.aestronglyMeasurable]
      exact lintegral_mono fun _ => min_le_right _ _
    _ ≤ eLpNorm J 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    _ ≤ _ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hj.1.aestronglyMeasurable, ENNReal.toReal_ofNat,hj.energy_eq hq h₂]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      refine lintegral_mono fun ω => ?_
      simpa only [Nat.cast_one,markMass,markSquare] using
        hp.markClip_le markSquare_meas markSquare_zero 1 ω

theorem RealPredictable.large_bound (hr : ξ.RealPredictable R) :
    capNorm P (fun ω => ∫ a, above 0 (R ω a) ∂ξ.N ω) ≤
      ∫⁻ ω, ξ.markMass cutSquare R ω ∂P := by
  have hp := hr.test_enn cutSquare_meas
  change _ ≤ ∫⁻ ω, ∫⁻ a, cutSquare (R ω a) ∂ξ.intensity ∂P
  rw [← ξ.compensation hp]
  apply lintegral_mono_ae
  filter_upwards [ξ.ae_null_of_lt_one] with ω hω
  have he : ξ.N ω {a | 1 < |R ω a|} ≤ ∫⁻ a, cutSquare (R ω a) ∂ξ.N ω := by
    have hm : MeasurableSet {a | 1 < |R ω a|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hr.path ω))
    rw [← setLIntegral_one,← lintegral_indicator hm]
    refine lintegral_mono fun a => ?_
    simpa [indicator,cutSquare] using above_count_bound 0 (R ω a)
  rcases lt_or_ge (ξ.N ω {a | 1 < |R ω a|}) 1 with h|h
  · have hu : (fun a => above 0 (R ω a)) =ᵐ[ξ.N ω] 0 := by
      have h₀ : ∀ᵐ a ∂ξ.N ω, ¬ 1 < |R ω a| := ae_iff.mpr (by simpa using hω _ h)
      filter_upwards [h₀] with a ha
      simp [above,ha]
    rw [integral_congr_ae hu]
    simp
  exact (min_le_left _ _).trans (h.trans he)

theorem RealPredictable.large_cap (hr : ξ.RealPredictable R) :
    capNorm P (fun ω => ∫ a, above 0 (R ω a) ∂ξ.N ω) ≤ 2 * ξ.markCap cutSquare R := by
  rw [two_mul]
  have h := hr.markClip cutSquare_meas cutSquare_zero 1
  refine le_trans (hr.clip_cap cutSquare_meas (J := fun ω =>
    ∫ a, above 0 (ξ.markClip cutSquare R 1 ω a) ∂ξ.N ω) ?_)
    (add_le_add le_rfl (h.large_bound.trans (lintegral_mono fun ω => ?_)))
  · exact ae_of_all _ fun ω hh => by
      rw [hr.markClip_eq cutSquare_meas (n := 1) (by simpa using hh)]
  · simpa only [Nat.cast_one] using hr.markClip_le cutSquare_meas cutSquare_zero 1 ω

end LevyIntegration.Noise
