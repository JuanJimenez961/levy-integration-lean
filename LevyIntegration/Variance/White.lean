module

public import LevyIntegration.Variance.Centering
public import LevyIntegration.DaniellCriterion

@[expose] public section

/-!
# Finite variance white noise and the general integral

The centered Lévy white noise integral of Balan is the compensated Poisson
integral of H z. For a predictable field of finite expected squared norm,
every general cutoff already equals a centered Poisson cutoff. Consequently
the Daniell, Lévy–Itô and mean-square constructions all agree.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H : Field d Ω} {R : MarkField d Ω} {I J : Ω → ℝ}

private theorem retained_adjust (j : ℕ) (x : ℝ) :
    adjust 2 (above j x) (above j x) = adjust 2 x x := by
  by_cases hx : 1 / ((j:ℝ) + 1) < |x|
  · rw [show above j x = x from ite_eq_left hx]
  have hx' : |x| ≤ 1 :=
    (le_of_not_gt hx).trans (div_le_self zero_le_one (by simp))
  simp only [adjust, show (1:ℝ) ≤ 2 by norm_num, ↓reduceIte,
    show above j x = 0 from ite_eq_right hx, show χ x = x from ite_eq_left hx',
    show χ 0 = 0 by simp [χ], sub_self]

/-- No leftover drift occurs at any transformed-jump cutoff. -/
theorem White.approx_eq (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) (j : ℕ) :
    ξ.approx H j =ᵐ[P] ξ.centered (retain (jump H) j) := by
  have hf := hw.finite_energy hH hE
  have hj := (hH.jump.truncate j).integrable_path
    (retain_first_finite (by norm_num) j hf)
  filter_upwards [hj, hH.finite (hw.admissible hH hE), hH.jump.finite_path hf] with ω h₁ h₂ h₃
  have hi := (tendsto_adjust (by norm_num : (0:ℝ) < 2) (hH.jump.path ω) (hH.jump.path ω)
    h₃ (by simp)).1
  have hz := hw.localDrift_zero H ω
  rw [ξ.localDrift_eq ω h₂.1 hi] at hz
  have he := ξ.retained_identity (H := H) (R := jump H) (p := 2) ω j
    (ae_of_all _ (fun _ => rfl)) (fun _ => h₁) (h₂.2 j).2
  simp_rw [retained_adjust, hz, sub_zero] at he
  simpa only [retainedSum, show (1:ℝ) ≤ 2 by norm_num, ↓reduceIte] using he.symm

/-- A different representative of the same random variable is a valid integral. -/
theorem CompensatedL2.congr_right (hi : ξ.CompensatedL2 R I) (he : I =ᵐ[P] J) :
    ξ.CompensatedL2 R J := by
  refine ⟨hi.1.congr he, ?_, ?_⟩
  · refine ne_top_of_le_ne_top hi.2.1 (le_of_eq ?_)
    exact lintegral_congr_ae (he.mono fun _ h => by dsimp only; rw [h])
  · intro F hp hf
    refine le_trans (le_of_eq ?_) (hi.2.2 hp hf)
    exact lintegral_congr_ae (he.mono fun _ h => by dsimp only; rw [h])

/-- In the finite variance class the general integral is exactly the
mean-square compensated integral of the marked lift. -/
theorem White.integral_iff (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) :
    ξ.IsIntegral H I ↔ ξ.CompensatedL2 (jump H) I := by
  let _ := ξ.isProbability
  have hf := hw.finite_energy hH hE
  constructor
  · intro hi
    obtain ⟨J,hj⟩ := exists_compensated hH.jump hf
    exact hj.congr_right (tendstoInMeasure_ae_unique (hj.converges hH.jump hf)
      (hi.2.congr (hw.approx_eq hH hE) (EventuallyEq.refl _ _)))
  · intro hi
    exact ⟨hw.admissible hH hE, (hi.converges hH.jump hf).congr
      (fun j => (hw.approx_eq hH hE j).symm) (EventuallyEq.refl _ _)⟩

/-- Equivalence with the integral defined by simple predictable sums. -/
theorem White.extension_iff (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) :
    ξ.Extension H I ↔ ξ.CompensatedL2 (jump H) I :=
  (extension_iff_integral hH).trans (hw.integral_iff hH hE)

/-- The common integral admits a measurable representative. -/
theorem White.exists_integral (hw : ξ.White) (hH : ξ.Predictable H)
    (hE : fieldEnergy H P ≠ ∞) :
    ∃ I : Ω → ℝ, Measurable I ∧ ξ.IsIntegral H I ∧ ξ.CompensatedL2 (jump H) I := by
  obtain ⟨I,hI,hi⟩ := integral_exists_measurable hH (hw.admissible hH hE)
  have hc := ((hw.integral_iff hH hE).mp hi).congr_right hI.ae_eq_mk
  exact ⟨hI.mk I, hI.measurable_mk, (hw.integral_iff hH hE).mpr hc, hc⟩

end LevyIntegration.Noise
