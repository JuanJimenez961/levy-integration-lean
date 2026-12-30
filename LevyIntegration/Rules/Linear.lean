module

public import LevyIntegration.Rules.Extension
import all LevyIntegration.SimpleLinear

@[expose] public section

/-! # Real linearity from subtraction and order continuity -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

theorem Extension.int_smul (hi : D.Extension H I) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (n : ℤ) : D.Extension ((n:ℝ) • H) ((n:ℝ) • I) := by
  induction n using Int.induction_on with
  | zero => simpa using D.extension_zero
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,add_smul,add_smul,one_smul,one_smul]
    exact ih.add hi hd (hp.smul _) hp
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,sub_smul,sub_smul,one_smul,one_smul]
    exact ih.sub hi hd (hp.smul _) hp

theorem DaniellIntegrable.smul (hi : D.DaniellIntegrable H) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (c : ℝ) : D.DaniellIntegrable (c • H) := by
  obtain ⟨I,hI⟩ := hi.exists_extension hp
  obtain ⟨n,hn⟩ := exists_nat_gt |c|
  refine (hI.int_smul hd hp (n:ℤ)).integrable.mono hd (hp.smul _) (hp.smul _) (fun z => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (le_abs_self _)) (abs_nonneg _)

theorem Extension.rat_smul (hi : D.Extension H I) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (q : ℚ) : D.Extension ((q:ℝ) • H) ((q:ℝ) • I) := by
  obtain ⟨J,hj⟩ := (hi.integrable.smul hd hp (q:ℝ)).exists_extension (hp.smul _)
  have h := hj.int_smul hd (hp.smul _) (q.den:ℤ)
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (q.den:ℝ) * (q:ℝ) = (q.num:ℝ) := by
    rw [Rat.cast_def,mul_div_cancel₀ _ hn]
  rw [Int.cast_natCast,smul_smul,hq] at h
  refine hj.congr ?_
  filter_upwards [h.unique (hi.int_smul hd hp q.num) (hp.smul _)] with ω hω
  simp only [Pi.smul_apply,smul_eq_mul] at hω ⊢
  exact mul_left_cancel₀ hn (by rw [← mul_assoc,hq,hω])

theorem Extension.smul (hi : D.Extension H I) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (c : ℝ) : D.Extension (c • H) (c • I) := by
  obtain ⟨J,hj⟩ := (hi.integrable.smul hd hp c).exists_extension (hp.smul c)
  obtain ⟨q,hq,ht⟩ := rational_scalars c
  let G := fun n => (q n:ℝ) • H
  have hl : Tendsto (fun n => D.mean (G n - c • H)) atTop (𝓝 0) := by
    refine hi.integrable.dominated hd hp (fun _ => (hp.smul _).sub (hp.smul _))
      (fun n z => ?_) (fun z => ?_)
    · simp only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← sub_mul,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_comm _ _).trans_le (hq n))
    · simpa only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_self] using
        (ht.mul_const (H z)).sub (tendsto_const_nhds (x := c*H z))
  have h := hj.tendsto_of_mean hd (hp.smul c) (fun n => hp.smul (q n:ℝ))
    (fun n => hi.rat_smul hd hp (q n)) hl
  obtain ⟨φ,hφ,hω⟩ := h.exists_seq_tendsto_ae
  refine hj.congr ?_
  filter_upwards [hω] with ω hw
  exact tendsto_nhds_unique hw ((ht.comp hφ.tendsto_atTop).mul_const (I ω))

theorem DaniellIntegrable.mul_bounded (hi : D.DaniellIntegrable H) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (hg : ξ.Predictable G) {c : ℝ} (hb : ∀ z, |G z| ≤ c) :
    D.DaniellIntegrable (G*H) := by
  refine (hi.smul hd hp c).mono hd (hp.smul c) (hg.mul hp) (fun z => ?_)
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hb z).trans (le_abs_self _)) (abs_nonneg _)

theorem DaniellIntegrable.mul_simple (hi : D.DaniellIntegrable H) (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (hg : ξ.SimpleField G) : D.DaniellIntegrable (G*H) := by
  obtain ⟨c,hc⟩ := (hg.2.1.image (fun x => |x|)).bddAbove
  exact hi.mul_bounded hd hp hg.1 (c := c) fun z => hc ⟨G z,mem_range_self _,rfl⟩

end SimpleRule
end LevyIntegration.Noise
