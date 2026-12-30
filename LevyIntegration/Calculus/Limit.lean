module

public import LevyIntegration.Calculus.Laws
import all LevyIntegration.LevelPredictable

@[expose] public section

/-! # Dominated convergence with a random bound uniform in the index -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {I J : Ω → ℝ} {R : Field d Ω → (Ω → ℝ) → Prop}

theorem predictableRegion_ae (ξ : Noise d P) {A : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ A) :
    ξ.PredictableRegion (Prod.snd ⁻¹' A) := by
  let _ := ξ.complete
  have hn : P Aᶜ = 0 := h
  have hm : MeasurableSet A := by
    simpa only [compl_compl] using (ξ.F.le 0 _
      (Filtration.IsComplete.measurableSet_of_null (𝓕 := ξ.F) hn 0)).compl
  refine ⟨hm.preimage measurable_snd,?_⟩
  have hp := (lifted_null_predictable (ξ := ξ) hn).compl
  have he : {z : ℝ≥0 × Ω | z.2 ∈ Aᶜ}ᶜ = Prod.snd ⁻¹' A := by ext; simp
  rw [he] at hp
  exact hp.preimage measurable_fst

namespace IntegralLaws

theorem indicator_ae (L : ξ.IntegralLaws R) (hi : R H I) {A : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ A) : R ((Prod.snd ⁻¹' A).indicator H) I := by
  let _ := ξ.complete
  have hm : MeasurableSet A := ξ.F.le 0 _ (Filtration.IsComplete.measurableSet_of_ae_eq
    (𝓕 := ξ.F) (i := 0) (μ := P) MeasurableSet.univ (by
      filter_upwards [h] with ω hω using iff_of_true hω (mem_univ ω)))
  obtain ⟨J,hj⟩ := L.dominated hi ((predictableRegion_ae ξ h).indicator (L.predictable hi))
    (ae_of_all _ fun ω => ⟨1,fun y => by rw [one_mul]; exact abs_indicator_le _ _ _⟩)
  refine L.congr hj ?_
  have he := L.locality hj hi hm (fun ω hω y => indicator_of_mem
    (show (y,ω) ∈ Prod.snd ⁻¹' A from hω) _)
  filter_upwards [h,(ae_restrict_iff' hm).mp he] with ω hω hu using hu hω

variable {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

/-- A random finite multiple of a single integrable field suffices.
The exceptional set is a single null set of outcomes, independent of the
space-time point. -/
theorem limit_pathwise (L : ξ.IntegralLaws R) (hg : R G J) (hp : ξ.Predictable H)
    (hk : ∀ n, R (F n) (K n))
    (h : ∀ᵐ ω ∂P, (∀ y, Tendsto (fun n => F n (y,ω)) atTop (𝓝 (H (y,ω)))) ∧
      ∃ c : ℝ, ∀ n y, |F n (y,ω)| ≤ c * |G (y,ω)|) :
    ∃ I, R H I ∧ TendstoInMeasure P K atTop I := by
  let A := {ω | (∀ y, Tendsto (fun n => F n (y,ω)) atTop (𝓝 (H (y,ω)))) ∧
    ∃ c : ℝ, ∀ n y, |F n (y,ω)| ≤ c * |G (y,ω)|}
  have ha : ∀ᵐ ω ∂P, ω ∈ A := h
  have hb (ω) (hω : ω ∈ A) : ∃ c : ℝ, ∀ y, |H (y,ω)| ≤ c * |G (y,ω)| ∧
      ∀ n, |F n (y,ω)| ≤ c * |G (y,ω)| := by
    obtain ⟨c,hc⟩ := hω.2
    exact ⟨c,fun y => ⟨le_of_tendsto (hω.1 y).abs (Eventually.of_forall fun n => hc n y),
      fun n => hc n y⟩⟩
  obtain ⟨I,hi⟩ := L.dominated hg hp (ha.mono fun ω hω => by
    obtain ⟨c,hc⟩ := hb ω hω
    exact ⟨c,fun y => (hc y).1⟩)
  let U := (Prod.snd ⁻¹' A).indicator H
  let V (n : ℕ) := (Prod.snd ⁻¹' A).indicator (F n)
  have hu : R U I := L.indicator_ae hi ha
  have hv (n) : R (V n) (K n) := L.indicator_ae (hk n) ha
  let E := fun z => ⨆ n, |U z - V n z|
  have he : ξ.Predictable E := by
    have hm (n) := ((L.predictable hu).sub (L.predictable (hv n))).abs
    exact ⟨Measurable.iSup fun n => (hm n).measurable,Measurable.iSup fun n => (hm n).predictable⟩
  have he' (ω) : ∃ c : ℝ, ∀ y n, |U (y,ω) - V n (y,ω)| ≤ c * |G (y,ω)| := by
    by_cases hω : ω ∈ A
    · obtain ⟨c,hc⟩ := hb ω hω
      refine ⟨c+c,fun y n => ?_⟩
      simp only [U,V,indicator,mem_preimage,hω,ite_true,add_mul]
      exact (abs_sub _ _).trans (add_le_add (hc y).1 ((hc y).2 n))
    exact ⟨0,by simp [U,V,hω]⟩
  obtain ⟨Z,hz⟩ := L.dominated hg he (ae_of_all _ fun ω => by
    obtain ⟨c,hc⟩ := he' ω
    refine ⟨c,fun y => ?_⟩
    have hnon : 0 ≤ E (y,ω) := le_ciSup_of_le ⟨_,mem_upperBounds.mpr
      (forall_mem_range.mpr (hc y))⟩ 0 (abs_nonneg _)
    rw [abs_of_nonneg hnon]
    exact ciSup_le (hc y))
  refine ⟨I,hi,L.limit hu hz hv (fun n z => ?_) (fun z => ?_)⟩
  · obtain ⟨c,hc⟩ := he' z.2
    exact (le_ciSup (f := fun n => |U z - V n z|)
      ⟨_,mem_upperBounds.mpr (forall_mem_range.mpr (hc z.1))⟩ n).trans (le_abs_self _)
  · by_cases hω : z.2 ∈ A
    · simpa only [V,U,indicator,mem_preimage,hω,ite_true] using hω.1 z.1
    simp [V,U,hω]

end IntegralLaws
end LevyIntegration.Noise
