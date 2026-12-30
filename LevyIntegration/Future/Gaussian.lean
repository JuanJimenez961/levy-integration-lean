module

public import LevyIntegration.Future.Orthogonality
import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Projecting a Gaussian Fourier character onto the common filtration -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace GaussianWhite
variable {W : ξ.GaussianWhite} {f : ST d → ℝ} {Y : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

theorem Integral.future_indep {E : Type*} [MeasurableSpace E]
    (hy : W.Integral (deterministic f) Y) (hf : Measurable f)
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0)
    {Z : Ω → E} (hz : Measurable[ξ.F s] Z) : IndepFun Z Y P := by
  let _ := ξ.isProbability
  obtain ⟨_,h,hh,he⟩ := hy
  let g := {y : ST d | (s:ℝ) < y.1}.indicator f
  have hm : Measurable g := hf.indicator (measurableSet_lt measurable_const measurable_fst)
  have hg : deterministic g =ᵐ[(base d).prod P] (h.val : ST d × Ω → ℝ) := by
    refine EventuallyEq.trans ?_ hh
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioi))]
      with z hz
    by_cases h' : (s:ℝ) < z.1.1
    · simp [deterministic,g,h']
    simp [deterministic,g,h',hs z.1 hz (le_of_not_gt h')]
  have hi : IndepFun Z (W.op h) P := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B hA hB
    exact W.future s _ (hz hA) h g hm hg (fun y h => by simp [g,h.not_gt]) B hB
  exact hi.congr EventuallyEq.rfl he.symm

theorem Integral.remaining (hy : W.Integral (deterministic f) Y) (hf : Measurable f)
    (hx : W.IsProcess (deterministic f) X) (t : ℝ≥0) {Z : Ω → ℂ} (hz : Measurable[ξ.F t] Z) :
    IndepFun Z (Y - X t) P := by
  let g := (Prod.fst ⁻¹' Ioc (0:ℝ) (t:ℝ)).indicator f
  have he : deterministic (Ω := Ω) g = upTo t (deterministic f) := by
    funext z
    simp only [g,deterministic,upTo,indicator,mem_preimage,mem_Ioc,mem_ofPred_eq]
    split_ifs <;> rfl
  have hi : W.Integral (deterministic (f - g)) (Y - X t) := by
    rw [show deterministic (Ω := Ω) (f - g) = deterministic f - deterministic g from rfl,he]
    exact hy.sub (hx.integral (fun _ => indicator_energy hy.energy) t)
  apply hi.future_indep (hf.sub (hf.indicator (measurable_fst measurableSet_Ioc))) _ hz
  intro y hy ht
  simp [g,hy,ht]

theorem Integral.phase_factor (hy : W.Integral (deterministic f) Y) (hf : Measurable f)
    (hx : W.IsProcess (deterministic f) X) (ha : MeasurableSet[ξ.F t] A) (u : ℝ) :
    (∫ ω in A, phase u (Y ω) ∂P) =
      (∫ ω in A, phase u (X t ω) ∂P) * ∫ ω, phase u (Y ω - X t ω) ∂P := by
  let _ := ξ.isProbability
  let Z := A.indicator fun ω => phase u (X t ω)
  have hm : Measurable[ξ.F t] Z :=
    ((phase_continuous u).measurable.comp (hx.adapted t)).indicator ha
  have hi := (hy.remaining hf hx t hm).comp measurable_id (phase_continuous u).measurable
  have h := hi.integral_mul_eq_mul_integral (hm.mono (ξ.F.le t) le_rfl).aestronglyMeasurable
    ((phase_continuous u).measurable.comp_aemeasurable
      (hy.memLp.aestronglyMeasurable.aemeasurable.sub hx.adapted.measurable.aemeasurable)
      ).aestronglyMeasurable
  have hA := ξ.F.le t _ ha
  change (∫ ω, Z ω * phase u (Y ω - X t ω) ∂P) =
    (∫ ω, Z ω ∂P) * ∫ ω, phase u (Y ω - X t ω) ∂P at h
  unfold Z at h
  rw [integral_indicator hA] at h
  rw [← h,← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω,indicator_of_mem hω,← phase_add,add_sub_cancel]
  simp [hω]

end GaussianWhite
end LevyIntegration.Noise
