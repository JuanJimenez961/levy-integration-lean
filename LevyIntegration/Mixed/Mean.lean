module

public import LevyIntegration.Mixed.Convergence

@[expose] public section

/-! # Triangle inequality and closure for the mixed Daniell mean -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

theorem Predictable.mul (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    ξ.Predictable (H*G) :=
  ⟨hp.measurable.mul hg.measurable,hp.predictable.mul hg.predictable⟩

theorem Predictable.div (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    ξ.Predictable (H/G) :=
  ⟨hp.measurable.div hg.measurable,hp.predictable.div hg.predictable⟩

theorem Predictable.abs (hp : ξ.Predictable H) : ξ.Predictable (fun z => |H z|) :=
  hp.comp (f := fun x => |x|) continuous_abs.measurable

namespace MixedBasis

theorem Admissible.smul (ha : B.Admissible H) (hp : ξ.Predictable H) (c : ℝ) :
    B.Admissible (c • H) := by
  obtain ⟨_,hi⟩ := B.exists_integral hp ha
  exact (hi.smul c).admissible

theorem Admissible.mul_bounded (ha : B.Admissible H) (hp : ξ.Predictable H)
    (hg : ξ.Predictable G) {c : ℝ} (hb : ∀ z, |G z| ≤ c) : B.Admissible (G*H) := by
  refine (ha.smul hp c).mono (hp.smul c) (hg.mul hp) fun z => ?_
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hb z).trans (le_abs_self _)) (abs_nonneg _)

theorem Admissible.mul_simple (ha : B.Admissible H) (hp : ξ.Predictable H)
    (hg : ξ.SimpleField G) : B.Admissible (G*H) := by
  obtain ⟨c,hc⟩ := (hg.2.1.image (fun x => |x|)).bddAbove
  exact ha.mul_bounded hp hg.1 (c := c) fun z => hc ⟨G z,mem_range_self _,rfl⟩

private theorem split_abs {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : |s| ≤ a+b) :
    |s / (a+b) * a| ≤ a ∧ |s / (a+b) * a| ≤ |s| := by
  by_cases h : a+b = 0
  · simp [h,ha]
  have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  rw [abs_mul,abs_div,abs_of_pos hp,abs_of_nonneg ha]
  refine ⟨mul_le_of_le_one_left ha ((div_le_one hp).mpr hs),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (abs_nonneg _)

private theorem subadditive_cap (x y : ℝ) :
    min 1 ‖x+y‖ₑ ≤ min 1 ‖x‖ₑ + min 1 ‖y‖ₑ := by
  rcases le_total 1 ‖x‖ₑ with hx|hx
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 ‖y‖ₑ with hy|hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right hx,min_eq_right hy]
  exact (min_le_right _ _).trans (eNorm_add_le _ _)

/-- Split a dominated test proportionally. The pieces need not be simple,
but each is admissible because its magnitude is bounded by that of the test. -/
theorem mean_add_le (B : ξ.MixedBasis) (hp : ξ.Predictable H) (hg : ξ.Predictable G) :
    B.rule.mean (H+G) ≤ B.rule.mean H + B.rule.mean G := by
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun X => iSup_le fun hx => ?_
  have hi := of_simple hs hx
  let A := fun z => |H z|
  let C := fun z => |G z|
  let F := S / (A+C)
  have hf : ξ.Predictable F := hs.1.div (hp.abs.add hg.abs)
  have hd (z) : |S z| ≤ A z + C z := (hb z).trans (abs_add_le _ _)
  have h1 (z) : |(F*A) z| ≤ |H z| ∧ |(F*A) z| ≤ |S z| :=
    split_abs (abs_nonneg _) (abs_nonneg _) (hd z)
  have h2 (z) : |(F*C) z| ≤ |G z| ∧ |(F*C) z| ≤ |S z| := by
    simpa only [F,Pi.mul_apply,Pi.div_apply,Pi.add_apply,add_comm (C z) (A z)] using
      split_abs (s := S z) (a := C z) (b := A z) (abs_nonneg _) (abs_nonneg _)
        ((hd z).trans_eq (add_comm _ _))
  obtain ⟨U,hu⟩ := B.exists_integral (hf.mul hp.abs)
    (hi.admissible.mono hs.1 (hf.mul hp.abs) (fun z => (h1 z).2))
  obtain ⟨V,hv⟩ := B.exists_integral (hf.mul hg.abs)
    (hi.admissible.mono hs.1 (hf.mul hg.abs) (fun z => (h2 z).2))
  have he : F*A + F*C = S := by
    rw [← mul_add]
    funext z
    simp only [F,Pi.mul_apply,Pi.div_apply,Pi.add_apply]
    by_cases h : A z + C z = 0
    · have hz := abs_nonpos_iff.mp ((hd z).trans_eq h)
      simp [hz]
    · exact div_mul_cancel₀ _ h
  have heq := hu.add hv
  rw [he] at heq
  calc
    _ ≤ ∫⁻ ω, min 1 ‖U ω‖ₑ + min 1 ‖V ω‖ₑ ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hi.unique heq] with ω hω
      rw [hω]
      exact subadditive_cap _ _
    _ ≤ _ := by
      rw [lintegral_add_left' (aemeasurable_const.min hu.aemeasurable.eNorm)]
      exact add_le_add (hu.mean_bound.trans (B.rule.mean_mono fun z => (h1 z).1))
        (hv.mean_bound.trans (B.rule.mean_mono fun z => (h2 z).1))

/-- Closedness of the domain under convergence to a predictable field in
the mixed mean. A diagonal choice of simple tests witnesses membership. -/
theorem admissible_of_mean_limit {F : ℕ → Field d Ω}
    (hp : ξ.Predictable H) (hf : ∀ n, ξ.Predictable (F n)) (ha : ∀ n, B.Admissible (F n))
    (hm : Tendsto (fun n => B.rule.mean (H-F n)) atTop (𝓝 0)) :
    B.Admissible H := by
  have hex (n : ℕ) : ∃ S, ξ.SimpleField S ∧ B.rule.mean (F n - S) ≤ (n:ℝ≥0∞)⁻¹ := by
    obtain ⟨X,hx⟩ := B.exists_integral (hf n) (ha n)
    obtain ⟨T,ht,hl⟩ := hx.extension.integrable
    have hn : (0:ℝ≥0∞) < (n:ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hn)).exists
    rw [B.rule.outerMean_eq ((hf n).sub (ht j).1)] at hj
    exact ⟨_,ht j,hj.le⟩
  choose S hs hb using hex
  apply (B.white.mixed_daniell_integrable_iff B.σ hp).mp
  refine ⟨S,hs,?_⟩
  have ht := hm.add ENNReal.tendsto_inv_nat_nhds_zero
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun n => ?_
  change B.rule.outerMean (H - S n) ≤ _
  rw [B.rule.outerMean_eq (hp.sub (hs n).1),
    show H - S n = (H - F n) + (F n - S n) by abel]
  exact (B.mean_add_le (hp.sub (hf n)) ((hf n).sub (hs n).1)).trans
    (add_le_add le_rfl (hb n))

end MixedBasis
end LevyIntegration.Noise
