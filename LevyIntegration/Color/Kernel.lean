module

public import LevyIntegration.Color.Envelope

@[expose] public section

/-! # Integrable kernels act on simple predictable tests -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {W : ξ.GaussianWhite} {κ : Space d → ℝ} {I J : Ω → ℝ} {a : ℝ}

namespace GaussianWhite

omit [MeasurableSpace Ω] in
theorem absoluteColor_bound (hk : Measurable κ) {R : ℝ≥0∞} (hb : ∀ z, ‖H z‖ₑ ≤ R) (z) :
    absoluteColor κ H z ≤ R * ∫⁻ x, ‖κ x‖ₑ := by
  have hm : Measurable (fun x => ‖κ (z.1.2 - x)‖ₑ) :=
    (hk.comp (measurable_const.sub measurable_id)).eNorm
  rw [← lintegral_sub_left_eq_self (fun x => ‖κ x‖ₑ) z.1.2,← lintegral_const_mul _ hm]
  exact lintegral_mono fun _ => mul_le_mul' (hb _) le_rfl

theorem absoluteColor_mass (hk : Measurable κ) (hp : Measurable H) (ω) :
    (∫⁻ y, absoluteColor κ H (y,ω) ∂base d) =
      (∫⁻ y, ‖H (y,ω)‖ₑ ∂base d) * ∫⁻ x, ‖κ x‖ₑ := by
  have hm : Measurable (fun y => absoluteColor κ H (y,ω)) :=
    (measurable_absoluteColor hk hp).comp measurable_prodMk_right
  have hf : Measurable (fun y => ‖H (y,ω)‖ₑ) := (hp.comp measurable_prodMk_right).eNorm
  unfold base
  rw [← lintegral_mul_const _ hf,lintegral_prod _ hm.aemeasurable,
    lintegral_prod (fun y => ‖H (y,ω)‖ₑ * ∫⁻ x, ‖κ x‖ₑ) (hf.mul measurable_const).aemeasurable]
  apply lintegral_congr
  intro t
  let f := fun y x : Space d => ‖H ((t,x),ω)‖ₑ * ‖κ (y-x)‖ₑ
  have h : Measurable (uncurry f) :=
    (hp.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_const)).eNorm.mul
      (hk.comp (measurable_fst.sub measurable_snd)).eNorm
  refine (lintegral_lintegral_swap (f := f) h.aemeasurable).trans ?_
  apply lintegral_congr
  intro x
  have hg : Measurable (fun y => ‖κ (y-x)‖ₑ) :=
    (hk.comp (measurable_id.sub measurable_const)).eNorm
  unfold f
  rw [lintegral_const_mul _ hg, lintegral_sub_right_eq_self (fun y => ‖κ y‖ₑ)]

theorem simple_bound (hs : ξ.SimpleField H) :
    ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ z, ‖H z‖ₑ ≤ R := by
  let A := hs.2.1.toFinset
  exact ⟨A.sup (fun x => ‖x‖ₑ), ne_of_lt ((Finset.sup_lt_iff bot_lt_top).mpr
    fun _ _ => lt_top_iff_ne_top.mpr eNorm_ne_top),
    fun z => Finset.le_sup (hs.2.1.mem_toFinset.mpr (mem_range_self z))⟩

theorem simple_convolvable_at (hk : Measurable κ) (hκ : Integrable κ)
    (hs : ξ.SimpleField H) (z : ST d × Ω) :
    Integrable (fun x => H ((z.1.1,x),z.2) * κ (z.1.2-x)) := by
  obtain ⟨R,hr,hb⟩ := simple_bound hs
  exact (integrable_at_iff hk hs.1.measurable z).mpr
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hr hκ.hasFiniteIntegral.ne)
      (absoluteColor_bound hk hb z))

theorem simple_convolvable (hk : Measurable κ) (hκ : Integrable κ) (hs : ξ.SimpleField H) :
    Convolvable κ H P := ae_of_all _ (simple_convolvable_at hk hκ hs)

theorem simple_absolute_bound (hk : Measurable κ) (hκ : Integrable κ) (hs : ξ.SimpleField H) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ω, absoluteEnergy κ H ω ≤ C := by
  obtain ⟨R,hr,hb⟩ := simple_bound hs
  obtain ⟨D,hd,hd',hz⟩ := hs.2.2
  let U := ∫⁻ x, ‖κ x‖ₑ
  have hu : U ≠ ∞ := hκ.hasFiniteIntegral.ne
  refine ⟨R * U * (R * base d D * U),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hr hu) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hr hd') hu), fun ω => ?_⟩
  have hm : Measurable (fun y => absoluteColor κ H (y,ω)) :=
    (measurable_absoluteColor hk hs.1.measurable).comp measurable_prodMk_right
  calc
    _ ≤ ∫⁻ y, R * U * absoluteColor κ H (y,ω) ∂base d := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [ENNReal.rpow_two,sq]
      exact mul_le_mul' (absoluteColor_bound hk hb _) le_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm,absoluteColor_mass hk hs.1.measurable,← lintegral_indicator_const hd R]
      refine mul_le_mul' le_rfl (mul_le_mul' (lintegral_mono fun y => ?_) le_rfl)
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy]
        exact hb _
      · rw [indicator_of_notMem hy,hz (y,ω) hy,eNorm_zero]

theorem simple_color_finite (hk : Measurable κ) (hκ : Integrable κ) (hs : ξ.SimpleField H) :
    fieldEnergy (color κ H) P ≠ ∞ := by
  let _ := ξ.isProbability
  obtain ⟨C,hc,hb⟩ := simple_absolute_bound hk hκ hs
  refine ne_top_of_le_ne_top (show (∫⁻ _ : Ω, C ∂P) ≠ ∞ by simpa using hc) ?_
  exact lintegral_mono fun ω => (energy_le_absolute κ H ω).trans (hb ω)

theorem absoluteColor_eq_of_nonneg (hk : Measurable κ) (hκ : Integrable κ)
    (hn : ∀ x, 0 ≤ κ x) (hs : ξ.SimpleField H) (z) :
    absoluteColor κ H z = ‖color κ (fun w => |H w|) z‖ₑ := by
  have hi := simple_convolvable_at hk hκ hs.abs z
  have hp (x) : 0 ≤ |H ((z.1.1,x),z.2)| * κ (z.1.2-x) :=
    mul_nonneg (abs_nonneg _) (hn _)
  unfold color spatial
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (integral_nonneg hp),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  apply lintegral_congr
  intro x
  simp only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn _),ENNReal.ofReal_mul (abs_nonneg _)]

theorem absoluteEnergy_eq_of_nonneg (hk : Measurable κ) (hκ : Integrable κ)
    (hn : ∀ x, 0 ≤ κ x) (hs : ξ.SimpleField H) :
    absoluteEnergy κ H = pathEnergy (color κ (fun z => |H z|)) := by
  funext ω
  simp only [absoluteEnergy,pathEnergy,energyDensity,absoluteColor_eq_of_nonneg hk hκ hn hs]

end GaussianWhite
end LevyIntegration.Noise
