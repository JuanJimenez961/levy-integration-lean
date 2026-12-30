module

public import LevyIntegration.SpatialDaniell.Approximation

@[expose] public section

/-! # The intrinsic Daniell mean on spatial simple tests -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration
open Noise

variable {α : Type*} [MeasurableSpace α] {s : Set ℝ}

open Randomization

namespace Spatial

variable {E : Type*} [MeasurableSpace E]

variable {d : ℕ} {μ : Measure (ℝ × E)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {H G : Integrand E Ω} {p : (ℝ × E) × Ω → α}

namespace Transport

variable {T : Transport d μ} {B : ξ.KernelModel} {C : LocalTriplet α}
    {I J : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- Supremum over integrable spatial tests dominated at every point. -/
def mean (T : Transport d μ) (B : ξ.KernelModel) (H : Integrand E Ω) : ℝ≥0∞ :=
  ⨆ (S : Integrand E Ω) (_ : Simple μ ξ S) (_ : ∀ q, |S q| ≤ |H q|)
    (I : Ω → ℝ) (_ : B.IsIntegral (T.pull S) I), capNorm P I

theorem capNorm_le (hs : Simple μ ξ G) (hi : B.IsIntegral (T.pull G) I)
    (hb : ∀ q, |G q| ≤ |H q|) : capNorm P I ≤ T.mean B H :=
  le_iSup_of_le G (le_iSup_of_le hs (le_iSup_of_le hb
    (le_iSup_of_le I (le_iSup_of_le hi le_rfl))))

theorem mean_mono (T : Transport d μ) (B : ξ.KernelModel) (h : ∀ q, |G q| ≤ |H q|) :
    T.mean B G ≤ T.mean B H :=
  iSup_le fun _ => iSup_le fun hs => iSup_le fun hb => iSup_le fun _ => iSup_le fun hi =>
    capNorm_le hs hi (fun q => (hb q).trans (h q))

omit m in
theorem pull_mono (T : Transport d μ) (h : ∀ q, |G q| ≤ |H q|) :
    ∀ z, |T.pull G z| ≤ |T.pull H z| := by
  rintro ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [T.pull_inside _ hy,T.pull_inside _ hy]
    exact h _
  rw [T.pull_outside _ hy,T.pull_outside _ hy]

omit m in
theorem pull_sub (T : Transport d μ) (H G : Integrand E Ω) :
    T.pull (H-G) = T.pull H - T.pull G := by
  funext ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · rw [Pi.sub_apply,T.pull_inside _ hy,T.pull_inside _ hy,T.pull_inside _ hy]
    rfl
  simp [T.pull_outside _ hy]

omit m in
theorem pull_limit (T : Transport d μ) {F : ℕ → Integrand E Ω}
    (ht : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (H q))) :
    ∀ z, Tendsto (fun n => T.pull (F n) z) atTop (𝓝 (T.pull H z)) := by
  rintro ⟨y,ω⟩
  by_cases hy : y ∈ T.domain
  · simp only [T.pull_inside _ hy]
    exact ht _
  simp [T.pull_outside _ hy]

theorem mean_le (T : Transport d μ) (B : ξ.KernelModel) (H : Integrand E Ω) :
    T.mean B H ≤ B.mean (T.pull H) :=
  iSup_le fun _ => iSup_le fun hs => iSup_le fun hb => iSup_le fun _ => iSup_le fun hi =>
    KernelModel.cap_le_mean (T.pull_simple hs) hi (T.pull_mono hb)

/-- The bound extends to all dominated integrable spatial fields, even
if the envelope itself has no integral. -/
theorem mean_bound [SigmaFinite μ] (h : T.Represents B C p)
    (hp : Measurable[predictableSpace ξ E] G) (hi : B.IsIntegral (T.pull G) I)
    (hb : ∀ q, |G q| ≤ |H q|) : capNorm P I ≤ T.mean B H := by
  obtain ⟨S,hs,hd,he,ht⟩ := approximation h hp
  choose Z hz using fun n => B.exists_integral (T.pull_predictable (hs n).1.1) (hs n).2
  have hl := hi.admissible.cap_limit (F := fun n => T.pull G - T.pull (S n))
    (fun n => hi.predictable.sub (hz n).predictable) (fun n => ?_) (fun z => by
      simpa using (tendsto_const_nhds (x := T.pull G z)).sub (T.pull_limit ht z))
  · obtain ⟨φ,_,hφ⟩ := (hi.tendsto_of_cap hz hl).exists_seq_tendsto_ae
    let U := fun n ω => min 1 ‖Z (φ n) ω‖ₑ
    have hu n : AEMeasurable (U n) P := aemeasurable_const.min (hz _).measurable.eNorm
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (u := atTop) hu).trans
      (liminf_le_of_frequently_le (Eventually.of_forall fun n =>
        capNorm_le (hs (φ n)).1 (hz (φ n)) (fun q => (hd _ q).trans (hb q))).frequently))
    filter_upwards [hφ] with ω hω
    exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.ge
  rw [← pull_sub]
  exact T.pull_mono (G := G-S n) (he n)

end Transport
end Spatial
end LevyIntegration
