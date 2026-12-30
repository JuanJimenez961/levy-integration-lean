module

public import LevyIntegration.Rules.Events
public import LevyIntegration.Calculus.Limit

@[expose] public section

/-! # Random bounds for all local, order-continuous Daniell rules -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

theorem DaniellIntegrable.of_pathDominated (hi : D.DaniellIntegrable H)
    (hd : D.OrderContinuousOnSimple) (hl : D.Local) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) (hb : PathDominated P G H) : D.DaniellIntegrable G := by
  let F := fun n : ℕ => clip G ((n:ℝ) • H)
  have hf n : ξ.Predictable (F n) := predictable_clip hg (hp.smul _)
  have hu n : D.DaniellIntegrable (F n) := (hi.smul hd hp (n:ℝ)).mono hd
    (hp.smul _) (hf n) (fun z => (clip_le _ _ z).1)
  refine hd.closed hg hf hu (hl.eventually_zero (fun n => hg.sub (hf n)) ?_)
  filter_upwards [hb.nat] with ω hω
  obtain ⟨n,hn⟩ := hω
  filter_upwards [eventually_ge_atTop n] with j hj
  intro y
  have he : |G (y,ω)| ≤ |((j:ℝ) • H) (y,ω)| := by
    refine (hn y).trans ?_
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (abs_nonneg _)
  simp only [F,Pi.sub_apply,clip,min_eq_left (abs_le.mp he).2,
    max_eq_right (abs_le.mp he).1,sub_self]

theorem integral_laws (hd : D.OrderContinuousOnSimple) (hl : D.Local) :
    ξ.IntegralLaws D.Integral :=
  laws hd hl (fun hp hg hi hb => hi.of_pathDominated hd hl hp hg hb)

/-- A single path-dependent multiplier is enough to obtain convergence
in the mean. The exceptional set may depend on the entire sequence. -/
theorem DaniellIntegrable.path_limit (hi : D.DaniellIntegrable H)
    (hd : D.OrderContinuousOnSimple) (hl : D.Local) (hp : ξ.Predictable H)
    (hf : ∀ n, ξ.Predictable (F n))
    (ht : ∀ᵐ ω ∂P, (∀ y, Tendsto (fun n => F n (y,ω)) atTop (𝓝 0)) ∧
      ∃ c : ℝ, ∀ n y, |F n (y,ω)| ≤ c * |H (y,ω)|) :
    Tendsto (fun n => D.mean (F n)) atTop (𝓝 0) := by
  let A := {ω | (∀ y, Tendsto (fun n => F n (y,ω)) atTop (𝓝 0)) ∧
      ∃ c : ℝ, ∀ n y, |F n (y,ω)| ≤ c * |H (y,ω)|}
  have ha : ∀ᵐ ω ∂P, ω ∈ A := ht
  let U n := (Prod.snd ⁻¹' A).indicator (F n)
  have hu n : ξ.Predictable (U n) := (predictableRegion_ae ξ ha).indicator (hf n)
  let E := fun z => ⨆ n, |U n z|
  have he : ξ.Predictable E :=
    ⟨Measurable.iSup (fun n => (hu n).abs.measurable),
      Measurable.iSup (fun n => (hu n).abs.predictable)⟩
  have hc (ω) : ∃ c : ℝ, ∀ y n, |U n (y,ω)| ≤ c * |H (y,ω)| := by
    by_cases h : ω ∈ A
    · obtain ⟨c,hc⟩ := h.2
      exact ⟨c,fun y n => by simpa only [U,indicator,mem_preimage,h,ite_true] using hc n y⟩
    exact ⟨0,by simp [U,h]⟩
  have hi' := hi.of_pathDominated hd hl hp he (ae_of_all _ fun ω => by
    obtain ⟨c,hc⟩ := hc ω
    refine ⟨c,fun y => ?_⟩
    have hnon : 0 ≤ E (y,ω) := le_ciSup_of_le ⟨_,mem_upperBounds.mpr
      (forall_mem_range.mpr (hc y))⟩ 0 (abs_nonneg _)
    rw [abs_of_nonneg hnon]
    exact ciSup_le (hc y))
  have ht' : Tendsto (fun n => D.mean (U n)) atTop (𝓝 0) := by
    refine hi'.dominated hd he hu (fun n z => ?_) (fun z => ?_)
    · obtain ⟨c,hc⟩ := hc z.2
      exact (le_ciSup (f := fun n => |U n z|)
        ⟨_,mem_upperBounds.mpr (forall_mem_range.mpr (hc z.1))⟩ n).trans (le_abs_self _)
    · by_cases h : z.2 ∈ A
      · simpa only [U,indicator,mem_preimage,h,ite_true] using h.1 z.1
      simp [U,h]
  have hz := hl.eventually_zero (fun n => (hf n).sub (hu n)) (ha.mono fun ω h =>
    Eventually.of_forall fun n y => by simp [U,h])
  have h := hz.add ht'
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  simpa only [sub_add_cancel] using hd.mean_add_le ((hf n).sub (hu n)) (U n)

end SimpleRule
end LevyIntegration.Noise
