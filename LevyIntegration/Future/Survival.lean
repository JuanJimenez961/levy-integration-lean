module

public import LevyIntegration.Gaussian.Version
public import LevyIntegration.Law.CountLaw
public import LevyIntegration.JumpTimes

@[expose] public section

/-! # No-point events and past-measurable weights -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

def voidEvent (ξ : Noise d P) (D : Set (Mark d)) : Set Ω := {ω | ξ.N ω D = 0}

def before (D : Set (Mark d)) (t : ℝ≥0) := D ∩ markTime ⁻¹' Iic (t:ℝ)

def survival (ξ : Noise d P) (A : Set Ω) (D : Set (Mark d)) (t : ℝ≥0) :=
  A ∩ ξ.voidEvent (before D t)

theorem voidEvent_union (ξ : Noise d P) (D E : Set (Mark d)) :
    ξ.voidEvent (D ∪ E) = ξ.voidEvent D ∩ ξ.voidEvent E :=
  Set.ext fun _ => measure_union_null_iff

@[simp] theorem voidEvent_empty (ξ : Noise d P) : ξ.voidEvent ∅ = univ := by
  ext
  simp [voidEvent]

theorem survival_measurable (hA : MeasurableSet[ξ.F s] A) (hD : MeasurableSet D)
    (hst : s ≤ t) : MeasurableSet[ξ.F t] (ξ.survival A D t) := by
  have h := ξ.adapted t _ (hD.inter (measurable_markTime measurableSet_Iic)) (fun _ h => h.2)
  exact (ξ.F.mono hst _ hA).inter (h (measurableSet_singleton 0))

theorem survival_anti (ξ : Noise d P) (A : Set Ω) (D : Set (Mark d)) :
    Antitone (ξ.survival A D) := by
  intro l r hlr ω h
  exact ⟨h.1,measure_mono_null (inter_subset_inter (Subset.refl D)
    (preimage_mono (Iic_subset_Iic.mpr (show (l:ℝ) ≤ r from hlr)))) h.2⟩

theorem survival_start (ξ : Noise d P) (A : Set Ω)
    (hs : ∀ z ∈ D, (s:ℝ) < markTime z) : ξ.survival A D s = A := by
  have h : before D s = ∅ := Set.eq_empty_of_forall_notMem fun z hz => (hs z hz.1).not_ge hz.2
  simp [survival,h]

theorem survival_end (ξ : Noise d P) (A : Set Ω)
    (ht : ∀ z ∈ D, markTime z ≤ (t:ℝ)) : ξ.survival A D t = A ∩ ξ.voidEvent D := by
  rw [survival,before,inter_eq_left.mpr (show D ⊆ markTime ⁻¹' Iic (t:ℝ) from ht)]

/-- On any subinterval the survival probability multiplies past event probabilities
by a deterministic number. -/
theorem survival_factor (hA : MeasurableSet[ξ.F s] A) (hD : MeasurableSet D)
    (hf : ξ.intensity D ≠ ∞) (hsl : s ≤ l) (hlr : l ≤ r) :
    ∃ p : ℝ≥0∞, p ≤ 1 ∧ ∀ E, MeasurableSet[ξ.F l] E →
      P (E ∩ ξ.survival A D r) = p * P (E ∩ ξ.survival A D l) := by
  let F := D ∩ markTime ⁻¹' Ioc (l:ℝ) (r:ℝ)
  have hm : MeasurableSet F := hD.inter (measurable_markTime measurableSet_Ioc)
  have he : before D r = before D l ∪ F := by
    ext z
    simp only [before,F,mem_union,mem_inter_iff,mem_preimage,mem_Iic,mem_Ioc]
    rcases le_or_gt (markTime z) (l:ℝ) with h|h
    · simp [h,h.trans (show (l:ℝ) ≤ r from hlr)]
    simp [h,h.not_ge]
  refine ⟨poissonMeasure (ξ.intensity F).toNNReal {0},prob_le_one,fun E hE => ?_⟩
  have h := ξ.count_law l (hE.inter (survival_measurable hA hD hsl)) hm
    (fun _ hz => hz.2.1) (ne_top_of_le_ne_top hf (measure_mono inter_subset_left)) 0
  rw [Nat.cast_zero] at h
  rw [survival,he,voidEvent_union,← inter_assoc A,← inter_assoc,mul_comm]
  exact h

theorem survival_integral (hA : MeasurableSet[ξ.F s] A) (hD : MeasurableSet D)
    (hf : ξ.intensity D ≠ ∞) (hsl : s ≤ l) (hlr : l ≤ r) {Z : Ω → ℂ}
    (hz : Measurable[ξ.F l] Z) :
    ‖∫ ω in ξ.survival A D r, Z ω ∂P‖ ≤ ‖∫ ω in ξ.survival A D l, Z ω ∂P‖ := by
  obtain ⟨p,hp,he⟩ := survival_factor hA hD hf hsl hlr
  have hm := hz.mono (ξ.F.le l) le_rfl
  have h : (P.restrict (ξ.survival A D r)).map Z = p • (P.restrict (ξ.survival A D l)).map Z := by
    ext S hS
    rw [smul_apply,Measure.map_apply hm hS,Measure.map_apply hm hS,
      Measure.restrict_apply (hm hS),Measure.restrict_apply (hm hS)]
    exact he _ (hz hS)
  have hz' (t) : (∫ ω in ξ.survival A D t, Z ω ∂P) =
      ∫ z, z ∂(P.restrict (ξ.survival A D t)).map Z :=
    (integral_map hm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
  rw [hz' r,h,integral_smul_measure,norm_smul,hz' l,Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using hp))

end LevyIntegration.Noise
