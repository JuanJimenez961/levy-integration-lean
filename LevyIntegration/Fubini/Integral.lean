module

public import LevyIntegration.Fubini.Representative
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-! # Evaluating a Bochner integral of L² classes

We test against finite-measure indicators. This only requires the integral
of the section L² norms, even for an infinite parameter measure.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Fubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {μ : Measure β} {h : α → Lp ℝ 2 μ} {H : α → β → ℝ}

private theorem finite (f : Lp ℝ 2 μ) {s : Set β} (ht : μ s < ∞) :
    IntegrableOn (⇑f) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr ht.ne
  exact ((Lp.memLp f).restrict s).integrable (by norm_num)

theorem norm_section_le (f : Lp ℝ 2 μ) {s : Set β} (hs : MeasurableSet s)
    (ht : μ s ≠ ∞) :
    ‖∫ b in s, ‖f b‖ ∂μ‖ ≤ ‖indicatorConstLp 2 hs ht (1 : ℝ)‖ * ‖f‖ := by
  let g := (Lp.memLp f).norm.toLp _
  have he : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable f)]
  have hi : (∫ b in s, ‖f b‖ ∂μ) = ∫ b in s, g b ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (Lp.memLp f).norm.coeFn_toLp.symm)
  rw [hi,← L2.inner_indicatorConstLp_one hs ht,← he]
  exact norm_inner_le_norm _ _

variable [SigmaFinite μ] [SFinite ρ]

omit [SFinite ρ] in
theorem integrable_prod_restrict (hh : Integrable h ρ) (hm : Measurable (uncurry H))
    (he : ∀ᵐ a ∂ρ, H a =ᵐ[μ] h a) {s : Set β} (hs : MeasurableSet s) (ht : μ s < ∞) :
    Integrable (uncurry H) (ρ.prod (μ.restrict s)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [he] with a ha
    exact (finite (h a) ht).congr (ae_restrict_of_ae ha.symm)
  · refine (hh.norm.const_mul ‖indicatorConstLp 2 hs ht.ne (1 : ℝ)‖).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [he] with a ha
    change ‖∫ b in s, ‖H a b‖ ∂μ‖ ≤ _
    rw [integral_congr_ae (ae_restrict_of_ae (ha.mono fun b hb => congrArg norm hb))]
    exact norm_section_le _ hs ht.ne

/-- Exchange parameter integration and the L² realization map, including
almost sure absolute integrability of the chosen sections. -/
theorem integral_ae (hh : Integrable h ρ) (hm : Measurable (uncurry H))
    (he : ∀ᵐ a ∂ρ, H a =ᵐ[μ] h a) :
    (∀ᵐ b ∂μ, Integrable (fun a => H a b) ρ) ∧
    (fun b => ∫ a, H a b ∂ρ) =ᵐ[μ] ⇑(∫ a, h a ∂ρ) := by
  have hi := fun s (hs : MeasurableSet s) ht => integrable_prod_restrict hh hm he hs ht
  refine ⟨ae_of_forall_measure_lt_top_ae_restrict _ (fun s hs ht =>
    (hi s hs ht).prod_left_ae),ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs ht => (hi s hs ht).integral_prod_right) (fun _ _ ht => finite _ ht) ?_⟩
  intro s hs ht
  rw [← integral_integral_swap (hi s hs ht),← L2.inner_indicatorConstLp_one hs ht.ne,
    ← integral_inner hh]
  refine integral_congr_ae ?_
  filter_upwards [he] with a ha
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae ha)

theorem memLp_integral (hh : Integrable h ρ) (hm : Measurable (uncurry H))
    (he : ∀ᵐ a ∂ρ, H a =ᵐ[μ] h a) :
    MemLp (fun b => ∫ a, H a b ∂ρ) 2 μ :=
  (Lp.memLp (∫ a, h a ∂ρ)).ae_eq (integral_ae hh hm he).2.symm

end LevyIntegration.Fubini
