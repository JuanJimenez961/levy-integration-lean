module

public import LevyIntegration.Future.Occupancy

@[expose] public section

/-! # Future Poisson counts, restrictions and deterministic jump integrals -/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}

theorem future_count (ξ : Noise d P) (hD : MeasurableSet D)
    (hs : ∀ z ∈ D, (s:ℝ) < markTime z) :
    Measurable[ξ.futurePoints s] (fun ω => ξ.N ω D) := by
  let t (n : ℕ) := s + n + 1
  let E (n : ℕ) := D ∩ spanningSets ξ.intensity n ∩ markTime ⁻¹' Iic (t n:ℝ)
  have he (n) : ξ.VoidWindow s (E n) := by
    refine ⟨(hD.inter (measurableSet_spanningSets ξ.intensity n)).inter
      (measurable_markTime measurableSet_Iic),ne_top_of_le_ne_top
      (measure_spanningSets_lt_top ξ.intensity n).ne (measure_mono fun _ hz => hz.1.2),
      fun z h => hs z h.1.1,t n,lt_of_le_of_lt le_self_add (lt_add_one _),fun _ h => h.2⟩
  have hm : Monotone E := by
    intro i j hij z hz
    exact ⟨⟨hz.1.1,spanningSets_mono hij hz.1.2⟩,le_trans hz.2
      (show (t i:ℝ) ≤ t j by simp [t,hij])⟩
  have hu : (⋃ n, E n) = D := by
    refine Subset.antisymm ?_ ?_
    · exact iUnion_subset fun _ _ hz => hz.1.1
    intro z hz
    obtain ⟨k,hk⟩ := exists_nat_gt (markTime z)
    obtain ⟨n,hn,hkn⟩ := ((eventually_mem_spanningSets ξ.intensity z).and
      (eventually_ge_atTop k)).exists
    refine mem_iUnion.mpr ⟨n,⟨hz,hn⟩,?_⟩
    change markTime z ≤ (t n:ℝ)
    simp only [t,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    linarith [show (0:ℝ) ≤ s from s.property,show (k:ℝ) ≤ n from Nat.cast_le.mpr hkn]
  have hc (n) : Measurable[ξ.futurePoints s] (fun ω => ξ.N ω (E n)) := by
    have h := (he n).measurable_count.ennreal_ofReal
    intro B hB
    apply futurePoints_congr (h hB)
    apply EventuallyEq.preimage
    filter_upwards [ξ.ae_nat_count (he n).1
      (fun z hz => s.property.trans_lt ((he n).2.2.1 z hz)) (he n).2.1] with ω hω
    obtain ⟨k,hk⟩ := hω
    exact (ENNReal.ofReal_toReal (hk.trans_ne (ENNReal.natCast_ne_top _))).symm
  have h' (ω) : ξ.N ω D = ⨆ n, ξ.N ω (E n) := by rw [← hm.measure_iUnion,hu]
  simp_rw [h']
  exact Measurable.iSup hc

theorem future_restriction (ξ : Noise d P) (s : ℝ≥0) :
    Measurable[ξ.futurePoints s]
      (fun ω => (ξ.N ω).restrict (markTime ⁻¹' Ioi (s:ℝ))) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  simp_rw [Measure.restrict_apply hB]
  exact ξ.future_count (hB.inter (measurable_markTime measurableSet_Ioi)) (fun _ h => h.2)

theorem future_sample (ξ : Noise d P) {g : Mark d → ℝ} (hg : Measurable g)
    (hs : ∀ z, 0 < markTime z → markTime z ≤ (s:ℝ) → g z = 0)
    (hi : ∀ᵐ ω ∂P, Integrable g (ξ.N ω)) :
    Measurable[ξ.futurePoints s] (fun ω => ∫ z, g z ∂ξ.N ω) := by
  let hm := ξ.future_restriction s
  have h := ((Measure.measurable_lintegral hg.ennreal_ofReal).comp hm).ennreal_toReal.sub
    ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).comp hm).ennreal_toReal
  intro B hB
  apply futurePoints_congr (h hB)
  apply EventuallyEq.preimage
  filter_upwards [hi,ξ.positiveTimes] with ω hω hp
  have hpos : ∀ᵐ z ∂ξ.N ω, 0 < markTime z := by
    rw [ae_iff]
    simpa only [not_lt,markTime] using hp
  refine Eq.trans ?_ (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (hω.integrableOn (s := markTime ⁻¹' Ioi (s:ℝ))))
  rw [← integral_indicator (measurable_markTime measurableSet_Ioi)]
  refine integral_congr_ae (hpos.mono fun z hz => ?_)
  by_cases h' : (s:ℝ) < markTime z
  · exact (indicator_of_mem (show z ∈ markTime ⁻¹' Ioi (s:ℝ) from h') _).symm
  rw [indicator_of_notMem (show z ∉ markTime ⁻¹' Ioi (s:ℝ) from h')]
  exact hs z hz (le_of_not_gt h')

theorem IsIntegral.future_measurable {f : ST d → ℝ} {Y : Ω → ℝ}
    (hy : ξ.IsIntegral (deterministic f) Y) (hf : Measurable f)
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0) :
    Measurable[ξ.futurePoints s] Y := by
  obtain ⟨k,_,hk⟩ := hy.2.exists_seq_tendsto_ae
  refine futurePoints_limit (f := fun n => ξ.approx (deterministic f) (k n)) ?_ hk
  intro n
  have hm : Measurable (fun z : Mark d => above (k n) (f z.1 * z.2)) := by
    exact (measurable_above _).comp ((hf.comp measurable_fst).mul measurable_snd)
  have h := ξ.future_sample (s := s) hm (fun z h h' => by
    simp [hs z.1 h h',above]) (((ξ.deterministic_predictable hf).finite hy.1).mono
      fun _ h => (h.2 (k n)).1)
  exact (h.const_add (∫ y, ξ.drift (f y) ∂base d)).sub_const
    (∫ a, χ (above (k n) (f a.1 * a.2)) ∂ξ.intensity)

end LevyIntegration.Noise
