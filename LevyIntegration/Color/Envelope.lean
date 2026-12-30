module

public import LevyIntegration.Color.Variation
import Mathlib.Analysis.MeanInequalitiesPow
public import LevyIntegration.Mixed.Mean
public import LevyIntegration.Variance.Colored.Convolution

@[expose] public section

/-!
# Domination before spatial convolution

The absolute convolution is an extended nonnegative integral. It can be infinite
even when the totalized real integral vanishes. Keeping it separate makes the
domain test meaningful before establishing absolute integrability.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

theorem SimpleField.abs (hs : ξ.SimpleField H) : ξ.SimpleField (fun z => |H z|) := by
  obtain ⟨hp,hr,D,hd,hf,hz⟩ := hs
  exact ⟨hp.abs, (hr.image (fun x => |x|)).subset (by
    rintro _ ⟨z,rfl⟩
    exact ⟨H z,mem_range_self z,rfl⟩), D,hd,hf,fun z h => by simp only [hz z h,abs_zero]⟩

namespace GaussianWhite

/-- Spatial convolution of the absolute values of the field and kernel. -/
def absoluteColor (κ : Space d → ℝ) (H : Field d Ω) (z : ST d × Ω) : ℝ≥0∞ :=
  ∫⁻ x, ‖H ((z.1.1,x),z.2)‖ₑ * ‖κ (z.1.2 - x)‖ₑ

/-- Energy controlling all sign choices on the original field. -/
def absoluteEnergy (κ : Space d → ℝ) (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, (absoluteColor κ H (y,ω)) ^ (2:ℝ) ∂base d

def capAbsolute (κ : Space d → ℝ) (H : Field d Ω) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, min 1 (absoluteEnergy κ H ω) ∂P

theorem measurable_absoluteColor (hk : Measurable κ) (hp : Measurable H) :
    Measurable (absoluteColor κ H) := by
  have h : Measurable (fun z : (ST d × Ω) × Space d =>
      ‖H ((z.1.1.1,z.2),z.1.2)‖ₑ * ‖κ (z.1.1.2 - z.2)‖ₑ) :=
    (hp.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).eNorm.mul (hk.comp (measurable_fst.fst.snd.sub measurable_snd)).eNorm
  exact h.lintegral_prod_right'

theorem measurable_absoluteEnergy (hk : Measurable κ) (hp : Measurable H) :
    Measurable (absoluteEnergy κ H) :=
  ((measurable_absoluteColor hk hp).pow_const (2:ℝ)).lintegral_prod_left'

omit [MeasurableSpace Ω] in
theorem absoluteColor_mono (κ : Space d → ℝ) (h : ∀ z, |G z| ≤ |H z|) (z) :
    absoluteColor κ G z ≤ absoluteColor κ H z := by
  refine lintegral_mono fun x => mul_le_mul' ?_ le_rfl
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (h ((z.1.1,x),z.2))

omit [MeasurableSpace Ω] in
theorem absoluteEnergy_mono (κ : Space d → ℝ) (h : ∀ z, |G z| ≤ |H z|) (ω) :
    absoluteEnergy κ G ω ≤ absoluteEnergy κ H ω :=
  lintegral_mono fun _ => ENNReal.rpow_le_rpow (absoluteColor_mono κ h _) (by norm_num)

omit [MeasurableSpace Ω] in
theorem color_le_absolute (κ : Space d → ℝ) (H : Field d Ω) (z) :
    ‖color κ H z‖ₑ ≤ absoluteColor κ H z := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [absoluteColor,eNorm_mul,le_refl]

omit [MeasurableSpace Ω] in
theorem energy_le_absolute (κ : Space d → ℝ) (H : Field d Ω) (ω) :
    pathEnergy (color κ H) ω ≤ absoluteEnergy κ H ω :=
  lintegral_mono fun _ => ENNReal.rpow_le_rpow (color_le_absolute κ H _) (by norm_num)

theorem integrable_at_iff (hk : Measurable κ) (hp : Measurable H) (z : ST d × Ω) :
    Integrable (fun x => H ((z.1.1,x),z.2) * κ (z.1.2-x)) ↔ absoluteColor κ H z ≠ ∞ := by
  have h : Measurable (fun x => H ((z.1.1,x),z.2) * κ (z.1.2-x)) :=
    (hp.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).mul
      (hk.comp (measurable_const.sub measurable_id))
  simp only [Integrable,h.aestronglyMeasurable,true_and,hasFiniteIntegral_iff_eNorm,
    eNorm_mul,absoluteColor,lt_top_iff_ne_top]

theorem ae_absoluteColor (hk : Measurable κ) (hp : Measurable H) {ω : Ω}
    (he : absoluteEnergy κ H ω ≠ ∞) :
    ∀ᵐ y ∂base d, absoluteColor κ H (y,ω) ≠ ∞ := by
  have h := ae_lt_top (((measurable_absoluteColor hk hp).comp
    (measurable_prodMk_right (y := ω))).pow_const (2:ℝ)) he
  filter_upwards [h] with y hy
  exact fun htop => hy.ne (ENNReal.rpow_eq_top_iff.mpr (.inr ⟨htop,by norm_num⟩))

theorem convolvable_of_absolute (hk : Measurable κ) (hp : Measurable H)
    (he : ∀ᵐ ω ∂P, absoluteEnergy κ H ω ≠ ∞) [SFinite P] :
    Convolvable κ H P := by
  have hm : MeasurableSet {z | absoluteColor κ H z ≠ ∞} :=
    (measurableSet_eq_fun (measurable_absoluteColor hk hp) measurable_const).compl
  have h : ∀ᵐ z ∂(base d).prod P, absoluteColor κ H z ≠ ∞ :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm
      (p := fun y ω => absoluteColor κ H (y,ω) ≠ ∞) hm).mpr
        (he.mono fun _ hω => ae_absoluteColor hk hp hω))
  exact h.mono fun z hz => (integrable_at_iff hk hp z).mpr hz

theorem absoluteColor_add_le (hk : Measurable κ) (hp : Measurable H) (G : Field d Ω) (z) :
    absoluteColor κ (H+G) z ≤ absoluteColor κ H z + absoluteColor κ G z := by
  have hm : Measurable (fun x => ‖H ((z.1.1,x),z.2)‖ₑ * ‖κ (z.1.2-x)‖ₑ) :=
    (hp.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).eNorm.mul
      (hk.comp (measurable_const.sub measurable_id)).eNorm
  unfold absoluteColor
  rw [← lintegral_add_left hm]
  exact lintegral_mono fun x => (mul_le_mul' (eNorm_add_le _ _) le_rfl).trans_eq
    (add_mul _ _ _)

theorem absoluteEnergy_add_le (hk : Measurable κ) (hp : Measurable H) (G : Field d Ω) (ω) :
    absoluteEnergy κ (H+G) ω ≤ 2 * (absoluteEnergy κ H ω + absoluteEnergy κ G ω) := by
  have hm : Measurable (fun y => (absoluteColor κ H (y,ω))^(2:ℝ)) :=
    ((measurable_absoluteColor hk hp).comp measurable_prodMk_right).pow_const (2:ℝ)
  unfold absoluteEnergy
  rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro y
  refine (ENNReal.rpow_le_rpow (absoluteColor_add_le hk hp G (y,ω))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simpa only [show (2:ℝ)-1 = 1 by norm_num,ENNReal.rpow_one] using
    ENNReal.rpow_add_le_mul_rpow_add_rpow (absoluteColor κ H (y,ω)) (absoluteColor κ G (y,ω))
      (by norm_num : (1:ℝ) ≤ 2)

theorem absoluteEnergy_sub_ne_top (hk : Measurable κ) (hp : Measurable H) {ω : Ω}
    (he : absoluteEnergy κ H ω ≠ ∞) (hg : absoluteEnergy κ G ω ≠ ∞) :
    absoluteEnergy κ (H-G) ω ≠ ∞ := by
  rw [sub_eq_add_neg]
  have hn : absoluteEnergy κ (-G) ω ≠ ∞ :=
    ne_top_of_le_ne_top hg (absoluteEnergy_mono κ (fun z => by simp) ω)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨he,hn⟩)) (absoluteEnergy_add_le hk hp (-G) ω)

end GaussianWhite
end LevyIntegration.Noise
