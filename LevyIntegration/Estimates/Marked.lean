module

public import LevyIntegration.Estimates.Cutoff

@[expose] public section

/-! # Orthogonality of the Gaussian and compensated Poisson integrals

The two predictable integrands may depend on both sources.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {W : ξ.GaussianWhite} {R S : MarkField d Ω} {I J : Ω → ℝ}

theorem CompensatedL2.cutoff_L2 (hi : ξ.CompensatedL2 R I) (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    Tendsto (fun n : ℕ => eLpNorm (ξ.markCutoff R n n - I) 2 P) atTop (𝓝 0) := by
  have := ξ.isProbability
  let U (n : ℕ) := markUpTo n (retain R n)
  have hm (n) : ξ.RealPredictable (U n) := (hp.truncate n).markUpTo n
  have h (n : ℕ) (z : Ω × Mark d) :
      uncurry (U n) z = 0 ∨ uncurry (U n) z = uncurry R z := by
    simp only [uncurry,U,markUpTo,indicator,retain,above]
    split_ifs <;> simp
  have hi' := finite_to_mark_memLp hp hf
  have hu (n) : MemLp (uncurry (U n)) 2 (P.prod ξ.intensity) := by
    apply hi'.mono (hm n).measurable.aestronglyMeasurable
    filter_upwards with z
    rcases h n z with he|he <;> simp [he]
  have he (n : ℕ) : eLpNorm (ξ.markCutoff R n n - I) 2 P =
      eLpNorm (uncurry (U n) - uncurry R) 2 (P.prod ξ.intensity) :=
    ((hp.compensated_cutoff hf n n).sub hi (hm n) hp (hu n) hi').isometry
      ((hm n).difference hp) ((hu n).sub hi')
  simp_rw [he]
  apply cut_limit hi' hu h
  have hpos : ∀ᵐ a ∂ξ.intensity, 0 < markTime a :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpos] with z hz
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (markTime z.2)),
    eventually_above (R z.1 z.2)] with n hn ha
  simp [uncurry,U,markUpTo,retain,ha,hz,hn]

theorem locallySquare_of_energy (he : fieldEnergy H P ≠ ∞) : LocallySquareIntegrable H P := by
  intro t
  refine ne_top_of_le_ne_top he (lintegral_mono fun ω => lintegral_mono fun y => ?_)
  simp only [upTo,indicator]
  split <;> simp

namespace GaussianWhite

theorem Integral.time_L2 (hi : W.Integral H I) (hx : W.IsProcess H X) :
    Tendsto (fun n : ℕ => eLpNorm (X n - I) 2 P) atTop (𝓝 0) := by
  have := ξ.isProbability
  have he := locallySquare_of_energy hi.energy
  simp_rw [fun n : ℕ => ((hx.integral he n).sub hi).isometry]
  apply cut_limit ((fieldEnergy_ne_top_iff hi.1.measurable).mp hi.energy)
    (fun n : ℕ => he.memLp_two hi.1 n)
  · intro n z
    simp only [upTo,indicator]
    split <;> simp
  have hpos : ∀ᵐ y ∂base d, 0 < y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos] with z hz
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.1.1)] with n hn
  simp [upTo,hz,hn]

/-- No independence hypothesis on the two random integrands is used. -/
theorem Integral.orthogonal (hi : W.Integral H I) (hj : ξ.CompensatedL2 R J)
    (hp : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞) :
    (∫ ω, I ω * J ω ∂P) = 0 := by
  have he := locallySquare_of_energy hi.energy
  have hl : LocallyFiniteEnergy H P := by
    intro t
    obtain ⟨_,h⟩ := W.exists_integral (hi.1.upTo t) (he t)
    exact h.localIntegral.finite
  obtain ⟨X,hx,_,_,hc⟩ := W.exists_continuous hi.1 hl
  exact orthogonal_limit hi.memLp hj.memLp_two (fun n : ℕ => (hx.integral he n).memLp)
    (fun n : ℕ => (hp.compensated_cutoff hf n n).memLp_two)
    (hi.time_L2 hx) (hj.cutoff_L2 hp hf) (fun n =>
      hx.orthogonal_cutoff (ae_of_all P hc) he hp hf n n)

end GaussianWhite
end LevyIntegration.Noise
