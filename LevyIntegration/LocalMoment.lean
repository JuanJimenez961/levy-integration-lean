module

public import LevyIntegration.Retained
public import LevyIntegration.Correction
public import LevyIntegration.Isometry

@[expose] public section

/-! # The moment inequality on an event of agreement -/
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {R : MarkField d Ω} {H G : Field d Ω} {p : ℝ}

/-- On the specified event the Poisson sums coincide path by path.
The difference of the two compensators is kept inside one integral. -/
theorem Noise.retained_identity (ξ : Noise d P) (ω : Ω) (j : ℕ)
    (hs : ∀ᵐ a ∂ξ.N ω, R ω a = H (a.1,ω) * a.2)
    (hr : 1 ≤ p → Integrable (retain R j ω) ξ.intensity)
    (hc : Integrable (fun a => χ (above j (jump H ω a))) ξ.intensity) :
    ξ.retainedSum p R j ω =
      ξ.approx H j ω - ((∫ y, ξ.drift (H (y,ω)) ∂base d) +
        ∫ a, adjust p (above j (R ω a)) (above j (jump H ω a)) ∂ξ.intensity) := by
  have hn : (∫ a, retain R j ω a ∂ξ.N ω) =
      ∫ a, above j (H (a.1,ω)*a.2) ∂ξ.N ω := by
    apply integral_congr_ae
    filter_upwards [hs] with a ha
    exact congrArg (above j) ha
  unfold retainedSum centered approx adjust
  by_cases hp : 1 ≤ p
  · simp only [hp, ↓reduceIte]
    change _ = _ - (_ + ∫ a, retain R j ω a - χ (above j (jump H ω a)) ∂ξ.intensity)
    rw [integral_sub (hr hp) hc, hn]
    unfold jump
    ring
  · simp only [hp, ↓reduceIte, zero_sub, integral_neg, hn]
    unfold jump
    ring

theorem Noise.localDrift_eq (ξ : Noise d P) (ω : Ω)
    (hd : Integrable (fun y => ξ.drift (H (y,ω))) (base d))
    (hi : Integrable (fun a => adjust p (R ω a) (jump H ω a)) ξ.intensity) :
    ξ.localDrift p H R ω = (∫ y, ξ.drift (H (y,ω)) ∂base d) +
        ∫ a, adjust p (R ω a) (jump H ω a) ∂ξ.intensity := by
  let _ := ξ.sigmaFinite
  change Integrable (ξ.correction p H R ω) ((base d).prod ξ.ν) at hi
  unfold localDrift
  rw [integral_add hd hi.integral_prod_left, ← integral_prod _ hi]
  rfl

theorem Noise.retained_limit {I : Ω → ℝ} {E : Set Ω} {φ : ℕ → ℕ}
    (hp : 0 < p) (hH : ξ.Predictable H) (hI : ξ.IsIntegral H I)
    (hR : ξ.RealPredictable R) (hE : MeasurableSet E) (ha : ξ.Agrees H R E)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞)
    (hφ : Tendsto φ atTop atTop)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => ξ.approx H (φ n) ω) atTop (𝓝 (I ω))) :
    ∀ᵐ ω ∂P.restrict E, Tendsto (fun n => ξ.retainedSum p R (φ n) ω) atTop
      (𝓝 (I ω - ξ.localDrift p H R ω)) := by
  have hr : ∀ᵐ ω ∂P, ∀ j, 1 ≤ p → Integrable (retain R j ω) ξ.intensity := by
    apply ae_all_iff.mpr
    intro j
    by_cases hp1 : 1 ≤ p
    · exact ((hR.truncate j).integrable_path (retain_first_finite hp1 j hf)).mono
        fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hp1 h).elim
  rw [ae_restrict_iff' hE]
  filter_upwards [hl, ha, hR.finite_path hf, hH.finite hI.1, hr] with ω hω h₁ h₂ h₃ h₄
  intro hw
  obtain ⟨hs, he⟩ := h₁ hw
  obtain ⟨hi, ht⟩ := tendsto_adjust hp (hR.path ω) (hH.jump.path ω) h₂ he
  rw [ξ.localDrift_eq ω h₃.1 hi]
  refine (hω.sub (tendsto_const_nhds.add (ht.comp hφ))).congr' ?_
  exact Eventually.of_forall fun n => (ξ.retained_identity ω (φ n) hs (h₄ _) (h₃.2 _).2).symm

/-- Scalar moment inequality, including exceptional events and the case p < 1. -/
theorem Noise.local_moment (ξ : Noise d P) (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 2) :
    ξ.LocalMoment p := by
  let _ := ξ.isProbability
  obtain ⟨C,hC,hb⟩ := ξ.retained_moment ξ.isometry hp hp2
  refine ⟨C, ?_⟩
  intro H I R E hH hI hR hE ha
  by_cases hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) = ∞
  · rw [hf, ENNReal.mul_top (by exact_mod_cast hC.ne')]
    exact le_top
  obtain ⟨φ,hφ,hl⟩ := hI.2.exists_seq_tendsto_ae
  have ht := Noise.retained_limit hp hH hI hR hE ha hf hφ.tendsto_atTop hl
  let f := fun j ω => ‖ξ.retainedSum p R (φ j) ω‖ₑ ^ p
  have hm : ∀ j, AEMeasurable (f j) (P.restrict E) :=
    fun j => ((hb hR hf (φ j)).1.eNorm.pow_const p).restrict
  calc
    _ = ∫⁻ ω in E, liminf (fun j => f j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ht] with ω hω
      exact (hω.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω in E, f j ω ∂P) atTop := lintegral_liminf_le' hm
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall fun j =>
      (setLIntegral_le_lintegral E (f j)).trans (hb hR hf (φ j)).2).frequently

end LevyIntegration
