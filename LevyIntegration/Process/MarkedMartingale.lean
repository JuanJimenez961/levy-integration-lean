module

public import LevyIntegration.Process.MarkedLimit
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

/-! # Martingale property for general compensated marked integrals -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {M : ℝ≥0 → Ω → ℝ}

/-- Restrict an increment to a past event and pass to the limit using the
same cutoff indices. This avoids any independence assumption on the kernel. -/
theorem RealPredictable.marked_martingale (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞)
    (hM : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t R) (M t)) (ha : Adapted ξ.F M) :
    Martingale M ξ.F P := by
  classical
  let _ := ξ.isProbability
  obtain ⟨Y,hY,-,-,k,hk,hu⟩ := hR.exists_marked_process hf
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun j => ξ.markCutoff R (k j) t ω)
      atTop (𝓝 (M t ω)) := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    filter_upwards [hu,(hM t).ae_eq (hY t) (hR.markUpTo t) (markUpTo_second t hf)]
      with ω hω he
    rw [he]
    exact (hω n).tendsto_at hn
  refine ⟨ha.stronglyAdapted, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (ξ.F.le s) (hM t).integrable
    (fun _ _ _ => (hM s).integrable.integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  let D : MarkField d Ω := fun ω a =>
    if ((s:ℝ) < markTime a ∧ markTime a ≤ t) ∧ ω ∈ A then R ω a else 0
  have hp : ξ.RealPredictable D := by
    constructor
    · have ht : Measurable (fun z : Ω × Mark d => markTime z.2) :=
        measurable_markTime.comp measurable_snd
      exact Measurable.ite (((measurableSet_lt measurable_const ht).inter
        (measurableSet_le ht measurable_const)).inter ((ξ.F.le _ _ hA).preimage measurable_fst))
        hR.measurable measurable_const
    · have he : MeasurableSet[(ξ.F.predictable.prod (borel (Space d))).prod (borel ℝ)]
          {z : ((ℝ≥0 × Ω) × Space d) × ℝ |
            ((s:ℝ) < (z.1.1.1:ℝ) ∧ (z.1.1.1:ℝ) ≤ t) ∧ z.1.1.2 ∈ A} := by
        simp only [NNReal.coe_lt_coe, NNReal.coe_le_coe]
        exact ((measurableSet_predictable_Ioc_prod (𝓕 := ξ.F) s t hA).preimage
          measurable_fst).preimage measurable_fst
      exact Measurable.ite he hR.predictable measurable_const
  have hd : (∫⁻ ω, ∫⁻ a, ‖D ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono fun ω => lintegral_mono fun a => ?_)
    unfold D
    split <;> simp
  obtain ⟨I,hI⟩ := exists_compensated hp hd
  obtain ⟨j,hj,hl⟩ := ((hI.converges hp hd).comp hk.tendsto_atTop).exists_seq_tendsto_ae
  have h1 := fun i => retain_first_finite (show (1:ℝ) ≤ 2 by norm_num) i hf
  have he : A.indicator (M t - M s) =ᵐ[P] I := by
    filter_upwards [hlim t,hlim s,hl,
      ae_all_iff.mpr fun i => (hR.truncate i).integrable_sample (h1 i),
      ae_all_iff.mpr fun i => (hR.truncate i).integrable_path (h1 i)] with ω ht hs hω hn hm
    refine tendsto_nhds_unique ?_ hω
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      apply ((ht.sub hs).comp hj.tendsto_atTop).congr
      intro i
      let r := k (j i)
      have eq : retain D r ω = fun a => Noise.markUpTo t (retain R r) ω a -
          Noise.markUpTo s (retain R r) ω a := by
        funext a
        have hst' : (s:ℝ) ≤ t := hst
        have hs' := s.coe_nonneg
        simp only [D,retain,hw,and_true,Noise.markUpTo,indicator,mem_Ioc,mem_preimage]
        split_ifs <;> simp [above] <;> grind
      change ξ.centered (Noise.markUpTo t (retain R r)) ω -
        ξ.centered (Noise.markUpTo s (retain R r)) ω = ξ.centered (retain D r) ω
      simp only [centered,eq,Noise.markUpTo]
      rw [integral_sub ((hn r).indicator (measurable_markTime measurableSet_Ioc))
          ((hn r).indicator (measurable_markTime measurableSet_Ioc)),
        integral_sub ((hm r).indicator (measurable_markTime measurableSet_Ioc))
          ((hm r).indicator (measurable_markTime measurableSet_Ioc))]
      ring
    · rw [indicator_of_notMem hw]
      apply tendsto_const_nhds.congr
      intro i
      change 0 = ξ.centered (retain D (k (j i))) ω
      simp [centered,retain,D,hw,above]
  have hz := (integral_congr_ae he).trans (hI.mean_zero hp hd)
  rw [integral_indicator (ξ.F.le s A hA),
    show M t - M s = fun ω => M t ω - M s ω from rfl,
    integral_sub (hM t).integrable.integrableOn (hM s).integrable.integrableOn, sub_eq_zero] at hz
  exact hz.symm

end LevyIntegration.Noise
