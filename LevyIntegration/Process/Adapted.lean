module

public import LevyIntegration.Process.Stopping
public import LevyIntegration.AdaptedCounts
public import Mathlib.Probability.Process.Adapted

@[expose] public section

/-!
# Adaptedness of the stochastic integral

For the integrals against the intensity and the drift, restriction to a fixed
time interval makes the integrands jointly measurable for the information at
its endpoint. For the sum over observed points we start with adapted counts.
The cutoff limit is measurable by completeness of the filtration.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {I : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- Joint measurability for the trace of the filtration at the endpoint. -/
theorem Predictable.measurable_upTo (hH : ξ.Predictable H) (t : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (ST d)).prod (ξ.F t)] (Noise.upTo t H) := by
  let c : ℝ → Iic t := fun s => ⟨min s.toNNReal t, min_le_right s.toNNReal t⟩
  have mc : Measurable c :=
    ((show Measurable (fun s : ℝ => s.toNNReal) by fun_prop).min measurable_const).subtype_mk
  let B : Field d Ω := fun z => H ((((c z.1.1).val : ℝ), z.1.2), z.2)
  let A := {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (t : ℝ)}
  have he : Noise.upTo t H = A.indicator B := by
    apply Set.indicator_congr
    intro z hz
    have hc : ((c z.1.1).val : ℝ) = z.1.1 := by
      dsimp only [c]
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hz.2), Real.coe_toNNReal _ hz.1.le]
    simp only [B, hc, Prod.mk.eta]
  rw [he]
  have hp := hH.predictable
  rw [← BorelSpace.measurable_eq] at hp
  have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := t)
  let : MeasurableSpace Ω := ξ.F t
  have mb : Measurable B := hp.comp ((mi.comp
    ((mc.comp measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.snd)
  exact mb.indicator ((measurableSet_lt measurable_const measurable_fst.fst).inter
    (measurableSet_le measurable_fst.fst measurable_const))

/-- The sum of a nonnegative predictable function over points up to t
is measurable at t, even on an unbounded spatial domain. -/
theorem adapted_sum (ξ : Noise d P) (t : ℝ≥0)
    {W : Set (ST d × ℝ)} (hW : MeasurableSet W)
    (hpos : ∀ z ∈ W, 0 < z.1.1) (hbound : ∀ z ∈ W, z.1.1 ≤ (t : ℝ))
    {f : Ω × (ST d × ℝ) → ℝ≥0∞} (hf : Measurable[generateFrom ξ.rectangles] f) :
    Measurable[ξ.F t] (fun ω => ∫⁻ a in W, f (ω,a) ∂ξ.N ω) := by
  refine @Measurable.ennreal_induction _ (generateFrom ξ.rectangles)
    (fun f => Measurable[ξ.F t] (fun ω => ∫⁻ a in W, f (ω,a) ∂ξ.N ω)) ?_ ?_ ?_ f hf
  · intro c E hE
    have heq (ω : Ω) : (∫⁻ a in W, E.indicator (fun _ => c) (ω,a) ∂ξ.N ω) =
        c * ξ.countIn W E ω := by
      simp only [← indicator_comp_right]
      exact lintegral_indicator_const ((ξ.rectangles_le _ hE).preimage measurable_prodMk_left) c
    simp_rw [heq]
    exact (ξ.adapted_countIn t hW hpos hbound hE).const_mul c
  · intro f g _ hf _ ihf ihg
    have hf' := hf.mono ξ.rectangles_le le_rfl
    have heq (ω : Ω) : (∫⁻ a in W, (f + g) (ω,a) ∂ξ.N ω) =
        (∫⁻ a in W, f (ω,a) ∂ξ.N ω) + ∫⁻ a in W, g (ω,a) ∂ξ.N ω :=
      lintegral_add_left (hf'.comp measurable_prodMk_left) _
    simp_rw [heq]
    exact ihf.add ihg
  · intro f hf hmono ih
    have hf' : ∀ n, Measurable (f n) := fun n => (hf n).mono ξ.rectangles_le le_rfl
    have heq (ω : Ω) : (∫⁻ a in W, ⨆ n, f n (ω,a) ∂ξ.N ω) =
        ⨆ n, ∫⁻ a in W, f n (ω,a) ∂ξ.N ω :=
      lintegral_iSup (fun n => (hf' n).comp measurable_prodMk_left)
        (fun _ _ hij a => hmono hij (ω,a))
    simp_rw [heq]
    let : MeasurableSpace Ω := ξ.F t
    exact Measurable.iSup ih

private theorem mark_coordinate (ξ : Noise d P) :
    @Measurable (Ω × (ST d × ℝ)) ℝ (generateFrom ξ.rectangles) (borel ℝ)
      (fun z => z.2.2) := by
  intro B hB
  apply measurableSet_generateFrom
  refine ⟨0,univ,{z | z.2 ∈ B},MeasurableSet.univ,?_,fun _ _ h => h,?_⟩
  · rw [← BorelSpace.measurable_eq] at hB
    exact hB.preimage measurable_snd
  · ext q
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

private theorem adapted_sample (t : ℝ≥0) {R : MarkField d Ω}
    (hR : ξ.RealPredictable R) (h0 : ∀ ω a, ¬(0 < a.1.1 ∧ a.1.1 ≤ (t : ℝ)) → R ω a = 0)
    (hf : ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω)) :
    Measurable[ξ.F t] (fun ω => ∫ a, R ω a ∂ξ.N ω) := by
  let _ := ξ.complete
  let W := {a : Mark d | 0 < a.1.1 ∧ a.1.1 ≤ (t : ℝ)}
  have hW : MeasurableSet W := (measurableSet_lt measurable_const measurable_fst.fst).inter
    (measurableSet_le measurable_fst.fst measurable_const)
  have hm (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg0 : g 0 = 0) :
      Measurable[ξ.F t] (fun ω => ∫⁻ a, g (R ω a) ∂ξ.N ω) := by
    let f := fun q : Ω × Mark d => g (R q.1 (((q.2.1.1.toNNReal : ℝ), q.2.1.2), q.2.2))
    have hpred : Measurable[generateFrom ξ.rectangles] f :=
      (hR.test_enn hg).comp
        ((ξ.time_measurable.prodMk ξ.spatial_measurable).prodMk ξ.mark_coordinate)
    have he (ω : Ω) : (∫⁻ a, g (R ω a) ∂ξ.N ω) = ∫⁻ a in W, f (ω,a) ∂ξ.N ω := by
      rw [← lintegral_indicator hW]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ W
      · simp only [indicator_of_mem ha, f, Real.coe_toNNReal _ ha.1.le, Prod.mk.eta]
      · rw [indicator_of_notMem ha, h0 ω a ha, hg0]
    simp_rw [he]
    exact ξ.adapted_sum t hW (fun _ h => h.1) (fun _ h => h.2) hpred
  have h₁ := hm ENNReal.ofReal (by fun_prop) (by simp)
  have h₂ := hm (fun x => ENNReal.ofReal (-x)) (by fun_prop) (by simp)
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    ((h₁.ennreal_toReal.sub h₂.ennreal_toReal) hA) (μ := P)
  apply EventuallyEq.preimage
  filter_upwards [hf] with ω hω using integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω

/-- Each approximation already uses only the information up to t. -/
theorem Predictable.approx_adapted (hH : ξ.Predictable H) {t : ℝ≥0}
    (ha : ξ.admissible (Noise.upTo t H)) (j : ℕ) :
    Measurable[ξ.F t] (ξ.approx (Noise.upTo t H) j) := by
  have hu := hH.measurable_upTo t
  have md := ξ.measurable_drift.comp hu
  have hD : Measurable[ξ.F t] (fun ω =>
      ∫ y, ξ.drift (Noise.upTo t H (y,ω)) ∂base d) := by
    let : MeasurableSpace Ω := ξ.F t
    exact md.stronglyMeasurable.integral_prod_left'.measurable
  have hC : Measurable[ξ.F t] (fun ω =>
      ∫ a, χ (above j (Noise.upTo t H (a.1,ω) * a.2)) ∂ξ.intensity) := by
    let : MeasurableSpace Ω := ξ.F t
    have hm : Measurable (fun q : Mark d × Ω =>
        χ (above j (Noise.upTo t H (q.1.1,q.2) * q.1.2))) :=
      measurable_χ.comp ((measurable_above j).comp
        ((hu.comp (measurable_fst.fst.prodMk measurable_snd)).mul measurable_fst.snd))
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  have hp := hH.upTo t
  have hN := adapted_sample t (hp.jump.truncate j)
    (by
      intro ω a ha
      simp [retain, LevyIntegration.jump, Noise.upTo, ha, above])
    (((hp.finite ha).mono fun _ h => (h.2 j).1))
  exact (hD.add hN).sub hC

theorem IsIntegral.adapted_at {t : ℝ≥0} (hi : ξ.IsIntegral (upTo t H) I)
    (hH : ξ.Predictable H) : Measurable[ξ.F t] I := by
  let _ := ξ.complete
  obtain ⟨ns, _, hns⟩ := hi.2.exists_seq_tendsto_ae
  have hmj := fun n => hH.approx_adapted hi.1 (ns n)
  have hm : Measurable[ξ.F t] (fun ω => liminf (fun n => ξ.approx (upTo t H) (ns n) ω) atTop) := by
    let : MeasurableSpace Ω := ξ.F t
    exact Measurable.liminf hmj
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (hm hA) (μ := P)
  apply EventuallyEq.preimage
  filter_upwards [hns] with ω hω using hω.liminf_eq.symm

theorem IsIntegralProcess.adapted (hi : ξ.IsIntegralProcess H X) (hH : ξ.Predictable H) :
    Adapted ξ.F X :=
  fun t => (hi t).adapted_at hH

end LevyIntegration.Noise
