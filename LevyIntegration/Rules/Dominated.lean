module

public import LevyIntegration.Rules.Triangle

@[expose] public section

/-!
# Dominated convergence and solidity of the Daniell domain

On a simple window clip the sequence at a fixed simple approximant. The
residual is controlled in mean by the error of that approximant.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

theorem DaniellIntegrable.dominated (hi : D.DaniellIntegrable H)
    (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H)
    (hf : ∀ n, ξ.Predictable (F n)) (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => D.mean (F n)) atTop (𝓝 0) := by
  obtain ⟨S,hs,hl⟩ := hi
  simp only [fun j => D.outerMean_eq (hp.sub (hs j).1)] at hl
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hδ := ENNReal.half_pos hε.ne'
  obtain ⟨j,hj⟩ := (hl.eventually_le_const hδ).exists
  have hu n := predictable_clip (hf n) (hs j).1
  have hc := hd _ (hs j) hu (fun n z => (clip_le _ _ z).1) (clip_tendsto ht (S j))
  filter_upwards [hc.eventually_le_const hδ] with n hn
  let A := clip (F n) (S j)
  have h (z) : |F n z| ≤ |S j z| + |(H-S j) z| :=
    (hb n z).trans (by
      simpa only [Pi.sub_apply,add_sub_cancel] using abs_add_le (S j z) (H z - S j z))
  calc
    D.mean (F n) = D.mean (A + (F n-A)) := by rw [add_sub_cancel]
    _ ≤ _ := (hd.mean_add_le (hu n) (F n-A)).trans
      ((add_le_add hn ((D.mean_mono (fun z => (residual_le h z).1)).trans hj)).trans_eq
        (ENNReal.add_halves ε))

theorem DaniellIntegrable.approximation (hi : D.DaniellIntegrable H)
    (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H)
    (hf : ∀ n, ξ.SimpleField (F n)) (hb : ∀ n z, |H z - F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z))) :
    Tendsto (fun n => D.outerMean (H-F n)) atTop (𝓝 0) := by
  simp only [fun n => D.outerMean_eq (hp.sub (hf n).1)]
  exact hi.dominated hd hp (fun n => hp.sub (hf n).1) hb (fun z => by
    simpa using (tendsto_const_nhds (x := H z)).sub (ht z))

theorem DaniellIntegrable.mono (hi : D.DaniellIntegrable H) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) (hb : ∀ z, |G z| ≤ |H z|) :
    D.DaniellIntegrable G := by
  obtain ⟨S,hs,_,he,ht⟩ := ξ.simple_dominated hg
  refine ⟨S,hs,?_⟩
  simp only [fun n => D.outerMean_eq (hg.sub (hs n).1)]
  exact hi.dominated hd hp (fun n => hg.sub (hs n).1) (fun n z => (he n z).trans (hb z))
    (fun z => by simpa using (tendsto_const_nhds (x := G z)).sub (ht z))

theorem OrderContinuousOnSimple.closed (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H)
    (hf : ∀ n, ξ.Predictable (F n)) (hi : ∀ n, D.DaniellIntegrable (F n))
    (ht : Tendsto (fun n => D.mean (H-F n)) atTop (𝓝 0)) :
    D.DaniellIntegrable H := by
  have hex (n : ℕ) : ∃ S, ξ.SimpleField S ∧ D.mean (F n - S) ≤ (n:ℝ≥0∞)⁻¹ := by
    obtain ⟨T,hT,hl⟩ := hi n
    have hn : (0:ℝ≥0∞) < (n:ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    obtain ⟨j,hj⟩ := (hl.eventually_le_const hn).exists
    rw [D.outerMean_eq ((hf n).sub (hT j).1)] at hj
    exact ⟨_,hT j,hj⟩
  choose S hs hb using hex
  refine ⟨S,hs,?_⟩
  have hl := ht.add ENNReal.tendsto_inv_nat_nhds_zero
  rw [zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) fun n => ?_
  change D.outerMean (H-S n) ≤ _
  rw [D.outerMean_eq (hp.sub (hs n).1),show H - S n = (H - F n) + (F n - S n) by abel]
  exact (hd.mean_add_le (hp.sub (hf n)) _).trans (add_le_add le_rfl (hb n))

end SimpleRule
end LevyIntegration.Noise
