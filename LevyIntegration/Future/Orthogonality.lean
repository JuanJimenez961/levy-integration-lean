module

public import LevyIntegration.Future.Mesh

@[expose] public section

/-! # Bounded continuous martingales against future no-point events

Across a partition a no-point indicator can be lost on only one interval.
Its interaction with the continuous martingale is therefore bounded in
expectation by the mean of the largest oscillation on the partition.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

namespace VoidLaw

variable {M : ℝ≥0 → Ω → ℂ} {T K : ℝ}

private theorem step (hA : MeasurableSet[ξ.F s] A) (hD : MeasurableSet D)
    (hf : ξ.intensity D ≠ ∞) (hsl : s ≤ l) (hlr : l ≤ r)
    (ha : Adapted ξ.F M) (hi : ∀ t, Integrable (M t) P)
    (hm : ∀ l r, l ≤ r → ∀ E, MeasurableSet[ξ.F l] E →
      (∫ ω in E, M l ω ∂P) = ∫ ω in E, M r ω ∂P)
    {w : Ω → ℝ} (hw : Integrable w P) (hb : ∀ ω, ‖M r ω - M l ω‖ ≤ w ω) :
    ‖∫ ω in ξ.survival A D r, M r ω ∂P‖ + ∫ ω in ξ.survival A D r, w ω ∂P ≤
      ‖∫ ω in ξ.survival A D l, M l ω ∂P‖ + ∫ ω in ξ.survival A D l, w ω ∂P := by
  let E := ξ.survival A D l
  let F := ξ.survival A D r
  have he : MeasurableSet[ξ.F l] E := survival_measurable hA hD hsl
  have hem : MeasurableSet E := ξ.F.le l E he
  have hfm : MeasurableSet F := ξ.F.le r F (survival_measurable hA hD (hsl.trans hlr))
  have hfe : F ⊆ E := ξ.survival_anti A D hlr
  have h₁ := survival_integral hA hD hf hsl hlr (ha l)
  have h₂ : ‖(∫ ω in F, M l ω ∂P) - ∫ ω in F, M r ω ∂P‖ ≤
      (∫ ω in E, w ω ∂P) - ∫ ω in F, w ω ∂P := by
    have hi' : Integrable (fun ω => M r ω - M l ω) P := (hi r).sub (hi l)
    have h : ‖∫ ω in E \ F, M r ω - M l ω ∂P‖ ≤ ∫ ω in E \ F, w ω ∂P :=
      (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi'.norm.integrableOn
        hw.integrableOn (hem.diff hfm) (fun ω _ => hb ω))
    rw [setIntegral_sdiff hfm hi'.integrableOn hfe,
      integral_sub (hi r).integrableOn (hi l).integrableOn,
      integral_sub (hi r).integrableOn (hi l).integrableOn,hm l r hlr E he,
      sub_self,zero_sub,neg_sub,setIntegral_sdiff hfm hw.integrableOn hfe] at h
    exact h
  have h₃ := norm_sub_norm_le (∫ ω in F, M r ω ∂P) (∫ ω in F, M l ω ∂P)
  rw [norm_sub_rev] at h₃
  dsimp [E,F] at h₂ h₃
  linarith

theorem vanish_on_void (hA : MeasurableSet[ξ.F s] A) (hD : MeasurableSet D)
    (hf : ξ.intensity D ≠ ∞) (hs : ∀ z ∈ D, (s:ℝ) < markTime z)
    (ht : ∀ z ∈ D, markTime z ≤ (t:ℝ)) (hst : s < t)
    (ha : Adapted ξ.F M) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖M t ω‖ ≤ K)
    (hm : ∀ l r, l ≤ r → ∀ E, MeasurableSet[ξ.F l] E →
      (∫ ω in E, M l ω ∂P) = ∫ ω in E, M r ω ∂P)
    (h₀ : M s =ᵐ[P] 0) :
    (∫ ω in A ∩ ξ.voidEvent D, M t ω ∂P) = 0 := by
  let _ := ξ.isProbability
  let T := (t:ℝ) - s
  have hT : 0 < T := sub_pos.mpr hst
  have ht' : s + T.toNNReal = t := by
    ext
    rw [NNReal.coe_add,Real.coe_toNNReal _ hT.le]
    exact add_sub_cancel _ _
  have hi (u) : Integrable (M u) P := (integrable_const K).mono'
    (ha.measurable (i := u)).aestronglyMeasurable (ae_of_all _ (hb u))
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' (mean_vanish s hT ha hc hK hb A)
  intro n
  let w := oscillation s T M n
  have hw : Integrable w P := (integrable_const (K+K)).mono'
    (measurable s T ha n).aestronglyMeasurable (ae_of_all _ fun ω =>
      bounded s T hK hb n ω)
  let Z := ξ.survival A D
  have he (i) (hi' : i ≤ n+1) :
      ‖∫ ω in Z (node s T n i), M (node s T n i) ω ∂P‖ +
        (∫ ω in Z (node s T n i), w ω ∂P) ≤ ∫ ω in A, w ω ∂P := by
    induction i with
    | zero =>
      have h : (∫ ω in A, M s ω ∂P) = 0 := by
        rw [integral_congr_ae (ae_restrict_of_ae h₀)]
        exact integral_zero _ _
      simp [Z,node_zero,survival_start ξ A hs,h]
    | succ i ih =>
      have hsl : s ≤ node s T n i := le_self_add
      exact (step hA hD hf hsl (node_mono s hT n i.le_succ) ha hi hm hw
        (inc_le s T M hi')).trans (ih (Nat.le_of_succ_le hi'))
  have he' := he (n+1) le_rfl
  rw [node_last,ht'] at he'
  rw [← survival_end ξ A ht]
  exact le_trans (le_add_of_nonneg_right (integral_nonneg (nonneg s T M n))) he'

end VoidLaw
end LevyIntegration.Noise
