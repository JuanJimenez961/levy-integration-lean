module

public import LevyIntegration.Mixed.Mean
public import LevyIntegration.Mixed.Process

@[expose] public section

/-! # Associativity of mixed Lévy integration

The integral of a simple test against the random measure weighted by
`H` is the original integral of the product. The weighted Daniell mean
is then defined by its own supremum over simple tests. The equality of
means and the identification of the extensions hold without a lower
bound on the weight.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

variable {K : Field d Ω}

/-- Integrate simple fields against the random measure with density `H`. -/
def weightedRule (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H) :
    ξ.SimpleRule where
  value S X := B.IsIntegral (S*H) X
  exists_value _ hs := B.exists_integral (hs.1.mul hp) (ha.mul_simple hp hs)
  measurable _ hi := hi.aemeasurable
  unique _ hi hj := hi.unique hj
  sub _ _ hi hj := by rw [sub_mul]; exact hi.sub hj

omit m in
private theorem divide_test (hs : ∀ z, |G z| ≤ |(K*H) z|) :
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

private theorem capped_le_weighted (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hg : ξ.Predictable G) (hi : B.IsIntegral (G*H) I) (hb : ∀ z, |G z| ≤ |K z|) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ (B.weightedRule hp ha).mean K := by
  let _ := ξ.isProbability
  obtain ⟨S,hs,hd,he,ht⟩ := ξ.simple_dominated hg
  let D := B.weightedRule hp ha
  choose X hx using fun j => D.exists_value _ (hs j)
  have hx' (j) : B.IsIntegral (S j * H) (X j) := hx j
  have hl := hi.tendsto_of_dominated hx' hi.predictable hi.admissible (fun j z => by
    simp only [Pi.mul_apply,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (he j z) (abs_nonneg _))
    (fun z => (ht z).mul_const _)
  obtain ⟨φ,_,hφ⟩ := hl.exists_seq_tendsto_ae
  let U := fun j ω => min 1 ‖X (φ j) ω‖ₑ
  have hU : ∀ j, AEMeasurable (U j) P := fun _ =>
    aemeasurable_const.min (hx' _).aemeasurable.eNorm
  calc
    _ = ∫⁻ ω, liminf (fun j => U j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hφ] with ω hω
      exact ((tendsto_const_nhds (x := (1:ℝ≥0∞))).min hω.eNorm).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, U j ω ∂P) atTop := lintegral_liminf_le' hU
    _ ≤ D.mean K := by
      refine liminf_le_of_frequently_le (Frequently.of_forall fun j => ?_)
      exact le_iSup_of_le (S (φ j)) (le_iSup_of_le (hs _) (le_iSup_of_le
        (fun z => (hd _ z).trans (hb z)) (le_iSup_of_le (X (φ j)) (le_iSup_of_le (hx _) le_rfl))))

/-- No measurability assumption on the argument of the inner mean is needed. -/
theorem weighted_mean (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (K : Field d Ω) : (B.weightedRule hp ha).mean K = B.rule.mean (K*H) := by
  apply le_antisymm
  · refine iSup_le fun S => iSup_le fun _ => iSup_le fun hb =>
      iSup_le fun I => iSup_le fun hi => ?_
    change B.IsIntegral (S*H) I at hi
    refine hi.mean_bound.trans (B.rule.mean_mono fun z => ?_)
    simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
  · refine iSup_le fun S => iSup_le fun hs => iSup_le fun hb =>
      iSup_le fun I => iSup_le fun hi => ?_
    obtain ⟨he,hb'⟩ := divide_test hb
    exact capped_le_weighted hp ha (hs.1.div hp) (he.symm ▸ of_simple hs hi) hb'

theorem weighted_outerMean (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hk : ξ.Predictable K) :
    (B.weightedRule hp ha).outerMean K = B.rule.outerMean (K*H) := by
  rw [SimpleRule.outerMean_eq _ hk,SimpleRule.outerMean_eq _ (hk.mul hp),weighted_mean]

theorem weighted_integrable_iff (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hk : ξ.Predictable K) :
    (B.weightedRule hp ha).DaniellIntegrable K ↔ B.Admissible (K*H) := by
  constructor
  · rintro ⟨S,hs,ht⟩
    refine admissible_of_mean_limit (hk.mul hp) (fun n => (hs n).1.mul hp)
      (fun n => ha.mul_simple hp (hs n)) ?_
    simpa only [fun j => (B.weightedRule hp ha).outerMean_eq (hk.sub (hs j).1),weighted_mean,sub_mul]
      using ht
  · intro hi
    obtain ⟨S,hs,_,he,ht⟩ := ξ.simple_dominated hk
    refine ⟨S,hs,?_⟩
    simp_rw [fun j => (B.weightedRule hp ha).outerMean_eq (hk.sub (hs j).1),weighted_mean]
    refine B.dominated_mean (hk.mul hp) hi (fun j => (hk.sub (hs j).1).mul hp) ?_ ?_
    · intro j z
      simp only [Pi.mul_apply,Pi.sub_apply,abs_mul]
      exact mul_le_mul_of_nonneg_right (he j z) (abs_nonneg _)
    · intro z
      simpa only [Pi.mul_apply,Pi.sub_apply,sub_self,zero_mul] using
        (((tendsto_const_nhds (x := K z)).sub (ht z)).mul_const (H z))

/-- Equality of values on the exact domain, including unbounded predictable
multipliers and the degenerate case of an identically zero weight. -/
theorem associativity (B : ξ.MixedBasis) (hp : ξ.Predictable H) (ha : B.Admissible H)
    (hk : ξ.Predictable K) :
    (B.weightedRule hp ha).Extension K I ↔ B.IsIntegral (K*H) I := by
  have aux {J : Ω → ℝ} (hj : B.IsIntegral (K*H) J) :
      (B.weightedRule hp ha).Extension K J := by
    obtain ⟨S,hs,hm⟩ := (B.weighted_integrable_iff hp ha hk).mpr hj.admissible
    choose X hx using fun j => (B.weightedRule hp ha).exists_value _ (hs j)
    refine ⟨S,X,hs,hx,hm,hj.tendsto_of_mean (F := fun j => S j * H) hx ?_⟩
    simpa only [fun j => (B.weightedRule hp ha).outerMean_eq (hk.sub (hs j).1),weighted_mean,sub_mul]
      using hm
  refine ⟨fun hi => ?_,aux⟩
  obtain ⟨J,hj⟩ := B.exists_integral (hk.mul hp)
    ((B.weighted_integrable_iff hp ha hk).mp hi.integrable)
  exact hj.congr ((aux hj).unique hi hk)

/-- On the half-line only local admissibility of the weight is required. -/
theorem process_associativity (B : ξ.MixedBasis) (hp : ξ.Predictable H)
    (ha : B.LocallyAdmissible H) (hk : ξ.Predictable K) {X : ℝ≥0 → Ω → ℝ} :
    (∀ t, (B.weightedRule (hp.upTo t) (ha t)).Extension K (X t)) ↔
      B.IsProcess (K*H) X := by
  have he (t) : K * upTo t H = upTo t (K*H) := by
    funext z
    simp only [upTo,Pi.mul_apply,indicator]
    split <;> simp
  simp_rw [fun t => B.associativity (hp.upTo t) (ha t) hk,he]
  exact ⟨fun h => ⟨hk.mul hp,h⟩,fun h => h.value⟩

end LevyIntegration.Noise.MixedBasis
