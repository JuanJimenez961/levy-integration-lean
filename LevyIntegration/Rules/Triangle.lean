module

public import LevyIntegration.Rules.Split

@[expose] public section

/-!
# Triangle inequality for Daniell means

It suffices to check order continuity on fields dominated by one simple test.
Splitting a simple test into two predictable fields generally loses simplicity.
Approximate those pieces from within, then estimate the remaining simple error.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

/-- Simple domination and pointwise convergence to zero suffice on finite windows. -/
def OrderContinuousOnSimple (D : ξ.SimpleRule) : Prop :=
  ∀ S : Field d Ω, ξ.SimpleField S → ∀ {F : ℕ → Field d Ω}, (∀ n, ξ.Predictable (F n)) →
    (∀ n z, |F n z| ≤ |S z|) → (∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) →
    Tendsto (fun n => D.mean (F n)) atTop (𝓝 0)

theorem value_zero (D : ξ.SimpleRule) : D.value 0 0 := by
  obtain ⟨I,hi⟩ := D.exists_value _ ξ.simpleField_zero
  simpa only [sub_self] using D.sub ξ.simpleField_zero ξ.simpleField_zero hi hi

theorem add (D : ξ.SimpleRule) (hs : ξ.SimpleField S) (ht : ξ.SimpleField T)
    (hi : D.value S I) (hj : D.value T J) : D.value (S+T) (I+J) := by
  simpa only [zero_sub,sub_neg_eq_add] using D.sub hs (ξ.simpleField_zero.sub ht) hi
    (D.sub ξ.simpleField_zero ht D.value_zero hj)

theorem cap_le (D : ξ.SimpleRule) (hs : ξ.SimpleField S) (hi : D.value S I)
    (hb : ∀ z, |S z| ≤ |H z|) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ D.mean H :=
  le_iSup_of_le S (le_iSup_of_le hs (le_iSup_of_le hb
    (le_iSup_of_le I (le_iSup_of_le hi le_rfl))))

theorem cap_add_le (x y : ℝ) :
    min 1 ‖x+y‖ₑ ≤ min 1 ‖x‖ₑ + min 1 ‖y‖ₑ := by
  rcases le_total 1 ‖x‖ₑ with hx|hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 ‖y‖ₑ with hy|hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right hx,min_eq_right hy]
  exact (min_le_right _ _).trans (eNorm_add_le _ _)

theorem expected_cap_add (hi : AEMeasurable I P) (J : Ω → ℝ) :
    (∫⁻ ω, min 1 ‖(I+J) ω‖ₑ ∂P) ≤
      (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) + (∫⁻ ω, min 1 ‖J ω‖ₑ ∂P) := by
  rw [← lintegral_add_left' (aemeasurable_const.min hi.eNorm)]
  exact lintegral_mono fun _ => cap_add_le _ _

theorem OrderContinuousOnSimple.mean_add_le (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (G : Field d Ω) :
    D.mean (H+G) ≤ D.mean H + D.mean G := by
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_
  let U := clip S H
  let V := S-U
  have hu := predictable_clip hs.1 hp
  have hv : ξ.Predictable V := hs.1.sub hu
  have hV := residual_le (S := S) (H := H) (G := G)
    (fun z => (hb z).trans (abs_add_le _ _))
  obtain ⟨A,ha,hA,_,hl⟩ := ξ.simple_dominated hu
  obtain ⟨B,hb',hB,_,hr⟩ := ξ.simple_dominated hv
  let E := fun n => S-(A n+B n)
  have he (n) : ξ.SimpleField (E n) := hs.sub ((ha n).add (hb' n))
  have hz : Tendsto (fun n => D.mean (E n)) atTop (𝓝 0) := by
    refine hd _ (hs.smul 3) (fun n => (he n).1) (fun n z => ?_) (fun z => ?_)
    · simp only [E,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      refine (abs_sub _ _).trans ?_
      have h1 := (hA n z).trans (clip_le S H z).2
      have h2 := (hB n z).trans (hV z).2
      linarith [abs_add_le (A n z) (B n z)]
    · have hv' : clip S H z + V z = S z := add_sub_cancel _ _
      have h := (tendsto_const_nhds (x := S z)).sub ((hl z).add (hr z))
      rw [hv',sub_self] at h
      exact h
  have ht := hz.add (tendsto_const_nhds (x := D.mean H + D.mean G))
  rw [zero_add] at ht
  refine ge_of_tendsto' ht fun n => ?_
  obtain ⟨X,hx⟩ := D.exists_value _ (ha n)
  obtain ⟨Y,hy⟩ := D.exists_value _ (hb' n)
  have hj := D.sub hs ((ha n).add (hb' n)) hi (D.add (ha n) (hb' n) hx hy)
  have h := expected_cap_add (D.measurable (he n) hj) (X+Y)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (D.cap_le (he n) hj (fun _ => le_rfl))
    ((expected_cap_add (D.measurable (ha n) hx) Y).trans
      (add_le_add (D.cap_le (ha n) hx fun z => (hA n z).trans (clip_le S H z).1)
        (D.cap_le (hb' n) hy fun z => (hB n z).trans (hV z).1))))

theorem mean_zero (D : ξ.SimpleRule) : D.mean 0 = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_)
  have hS : S = 0 := by
    funext z
    simpa using hb z
  subst S
  rw [← lintegral_zero (μ := P)]
  apply lintegral_mono_ae
  filter_upwards [D.unique hs hi D.value_zero] with ω hω
  simp [hω]

theorem mean_neg (D : ξ.SimpleRule) (H : Field d Ω) : D.mean (-H) = D.mean H :=
  le_antisymm (D.mean_mono (fun _ => by simp)) (D.mean_mono (fun _ => by simp))

theorem OrderContinuousOnSimple.mean_sub_le (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (G : Field d Ω) :
    D.mean (H-G) ≤ D.mean H + D.mean G := by
  rw [sub_eq_add_neg,← D.mean_neg G]
  exact hd.mean_add_le hp (-G)

end SimpleRule
end LevyIntegration.Noise
