module

public import LevyIntegration.Rules.Linear

@[expose] public section

/-! # Weighting an integral rule by an integrable predictable field -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

theorem divide_test {β : Type*} {G H K : β → ℝ} (hs : ∀ z, |G z| ≤ |(K*H) z|) :
    (G/H)*H = G ∧ ∀ z, |(G/H) z| ≤ |K z| := by
  have hz (z) (h : H z = 0) : G z = 0 := by
    have hb := hs z
    rw [Pi.mul_apply,h,mul_zero,abs_zero] at hb
    exact abs_nonpos_iff.mp hb
  constructor
  · funext z
    rw [Pi.mul_apply,Pi.div_apply]
    by_cases h : H z = 0
    · simp [h,hz z h]
    · exact div_mul_cancel₀ _ h
  · intro z
    rw [Pi.div_apply,abs_div]
    by_cases h : H z = 0
    · simp [h]
    · rw [div_le_iff₀ (abs_pos.mpr h),← abs_mul]
      exact hs z

variable (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H) (hi : D.DaniellIntegrable H)

/-- Simple values against the weighted integrator are extended values of the product. -/
def weighted (D : ξ.SimpleRule) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (hi : D.DaniellIntegrable H) : ξ.SimpleRule where
  value S I := D.Extension (S*H) I
  exists_value _ hs := (hi.mul_simple hd hp hs).exists_extension (hs.1.mul hp)
  measurable _ h := h.aemeasurable
  unique hs ha hb := ha.unique hb (hs.1.mul hp)
  sub hs ht ha hb := by
    rw [sub_mul]
    exact ha.sub hb hd (hs.1.mul hp) (ht.1.mul hp)

theorem weighted_le (G : Field d Ω) : (D.weighted hd hp hi).mean G ≤ D.mean (G*H) := by
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun X => iSup_le fun hx => ?_
  change D.Extension (S*H) X at hx
  refine (hx.mean_bound hd (hs.1.mul hp)).trans (D.mean_mono (fun z => ?_))
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)

theorem weighted_continuous : (D.weighted hd hp hi).OrderContinuousOnSimple := by
  intro S hs F hf hb ht
  have h : Tendsto (fun n => D.mean (F n*H)) atTop (𝓝 0) := by
    refine (hi.mul_simple hd hp hs).dominated hd (hs.1.mul hp) (fun n => (hf n).mul hp)
      (fun n z => ?_) (fun z => ?_)
    · simp only [Pi.mul_apply,abs_mul]
      exact mul_le_mul_of_nonneg_right (hb n z) (abs_nonneg _)
    · simpa only [Pi.mul_apply,zero_mul] using (ht z).mul_const (H z)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => weighted_le hd hp hi (F n))

theorem extension_weighted (hg : ξ.Predictable G) (hj : D.Extension (G*H) J) :
    (D.weighted hd hp hi).Extension G J := by
  obtain ⟨S,hs,_,he,ht⟩ := ξ.simple_dominated hg
  choose X hx using fun n => (D.weighted hd hp hi).exists_value _ (hs n)
  have hm : Tendsto (fun n => D.mean (G*H - S n*H)) atTop (𝓝 0) := by
    refine hj.integrable.dominated hd (hg.mul hp)
      (fun n => (hg.mul hp).sub ((hs n).1.mul hp)) (fun n z => ?_) (fun z => ?_)
    · simp only [Pi.sub_apply,Pi.mul_apply,← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (he n z) (abs_nonneg _)
    · simpa only [Pi.sub_apply,Pi.mul_apply,sub_self] using
        (tendsto_const_nhds (x := G z * H z)).sub ((ht z).mul_const (H z))
  refine ⟨S,X,hs,hx,?_,hj.tendsto_of_mean hd (hg.mul hp) (fun n => (hs n).1.mul hp) hx ?_⟩
  · simp only [fun n => (D.weighted hd hp hi).outerMean_eq (hg.sub (hs n).1)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => bot_le) (fun n => ?_)
    simpa only [sub_mul] using weighted_le hd hp hi (G-S n)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => bot_le) (fun n => D.mean_mono (fun z => ?_))
    simp only [Pi.sub_apply]
    exact (abs_sub_comm _ _).le

/-- Exact equality of means. The test field need not be predictable. -/
theorem weighted_mean (G : Field d Ω) : (D.weighted hd hp hi).mean G = D.mean (G*H) := by
  refine le_antisymm (weighted_le hd hp hi G) ?_
  refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun X => iSup_le fun hx => ?_
  obtain ⟨he,hb'⟩ := divide_test hb
  have h := extension_weighted hd hp hi (hs.1.div hp)
    (show D.Extension (S / H * H) X by rw [he]; exact D.extension_of_simple hs hx)
  exact (h.mean_bound (weighted_continuous hd hp hi) (hs.1.div hp)).trans
    ((D.weighted hd hp hi).mean_mono hb')

theorem weighted_integrable_iff (hg : ξ.Predictable G) :
    (D.weighted hd hp hi).DaniellIntegrable G ↔ D.DaniellIntegrable (G*H) := by
  constructor
  · rintro ⟨S,hs,ht⟩
    refine hd.closed (hg.mul hp) (fun n => (hs n).1.mul hp)
      (fun n => hi.mul_simple hd hp (hs n)) ?_
    simpa only [fun n => (D.weighted hd hp hi).outerMean_eq (hg.sub (hs n).1),
      weighted_mean,sub_mul] using ht
  · intro h
    obtain ⟨J,hj⟩ := h.exists_extension (hg.mul hp)
    exact (extension_weighted hd hp hi hg hj).integrable

theorem associativity (hg : ξ.Predictable G) :
    (D.weighted hd hp hi).Extension G I ↔ D.Extension (G*H) I := by
  refine ⟨fun hx => ?_,extension_weighted hd hp hi hg⟩
  obtain ⟨J,hj⟩ := ((weighted_integrable_iff hd hp hi hg).mp hx.integrable).exists_extension
    (hg.mul hp)
  exact hj.congr ((extension_weighted hd hp hi hg hj).unique hx hg)

theorem scale_test {β : Type*} {G H : β → ℝ} {a : ℝ} (h : ∀ z, |G z| ≤ |(a • H) z|) :
    a • (a⁻¹ • G) = G ∧ ∀ z, |(a⁻¹ • G) z| ≤ |H z| := by
  by_cases ha : a = 0
  · subst a
    have hG : G = 0 := by
      funext z
      simpa using h z
    simp [hG]
  refine ⟨smul_inv_smul₀ ha G,fun z => ?_⟩
  have h' := mul_le_mul_of_nonneg_left (h z) (abs_nonneg a⁻¹)
  simpa only [Pi.smul_apply,smul_eq_mul,← abs_mul,← mul_assoc,inv_mul_cancel₀ ha,one_mul] using h'

end SimpleRule
end LevyIntegration.Noise
