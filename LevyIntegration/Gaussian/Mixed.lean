module

public import LevyIntegration.Gaussian.Local
public import LevyIntegration.WindowMean

@[expose] public section

/-! # A common Daniell integral for Gaussian and jump noise

The simple value is the Lévy integral plus a constant multiple of the
white Gaussian integral. The construction needs no independence beyond
the source assumptions. A joint law is a separate requirement for
identifying the distribution of the sum.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

/-- The simple integral of the mixed noise, allowing arbitrary versions. -/
def mixedRule (W : ξ.GaussianWhite) (σ : ℝ) : ξ.SimpleRule where
  value H I := ∃ J G, ξ.IsIntegral H J ∧ W.Integral H G ∧
    I =ᵐ[P] (fun ω => J ω + σ * G ω)
  exists_value F hs := by
    obtain ⟨J,hj⟩ := ξ.simple_exists F hs
    obtain ⟨G,hg⟩ := W.exists_integral hs.1 hs.finite_energy
    exact ⟨_,J,G,hj,hg,EventuallyEq.rfl⟩
  measurable hs h := by
    obtain ⟨J,G,hj,hg,he⟩ := h
    exact ((hj.aemeasurable hs.1).add (aemeasurable_const.mul
      hg.memLp.aestronglyMeasurable.aemeasurable)).congr he.symm
  unique _ hi hj := by
    obtain ⟨X,Y,hx,hy,he⟩ := hi
    obtain ⟨U,V,hu,hv,hf⟩ := hj
    filter_upwards [he,hf,tendstoInMeasure_ae_unique hx.2 hu.2,hy.unique hv] with ω hi hj h₁ h₂
    exact hi.trans ((congrArg₂ (· + ·) h₁ (congrArg (σ * ·) h₂)).trans hj.symm)
  sub hs ht hi hj := by
    obtain ⟨X,Y,hx,hy,he⟩ := hi
    obtain ⟨U,V,hu,hv,hf⟩ := hj
    refine ⟨X-U,Y-V,ξ.linear hs.1 ht.1 hx hu,hy.sub hv,?_⟩
    filter_upwards [he,hf] with ω hi hj
    simp only [Pi.sub_apply,hi,hj,mul_sub]
    ring

variable (W) (σ : ℝ)

private theorem cap_bound (x y : ℝ) :
    min 1 ‖x + σ * y‖ₑ ≤ min 1 ‖x‖ₑ + (1 + ‖σ‖ₑ) * min 1 ‖y‖ₑ := by
  by_cases hx : 1 ≤ ‖x‖ₑ
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans le_self_add
  by_cases hy : 1 ≤ ‖y‖ₑ
  · rw [min_eq_left hy,mul_one]
    exact (min_le_left _ _).trans (le_self_add.trans le_add_self)
  rw [min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
  exact (min_le_right _ _).trans ((eNorm_add_le _ _).trans (add_le_add le_rfl
    (by rw [eNorm_mul]; exact mul_le_mul' le_add_self le_rfl)))

/-- The Daniell distance for the sum is bounded by the two component distances. -/
theorem mixed_mean_le (H : Field d Ω) :
    (W.mixedRule σ).mean H ≤ ξ.daniellMean H + (1 + ‖σ‖ₑ) * W.rule.mean H := by
  refine iSup_le fun F => iSup_le fun hs => iSup_le fun hb =>
    iSup_le fun I => iSup_le fun hi => ?_
  obtain ⟨J,G,hj,hg,he⟩ := hi
  have hm : AEMeasurable (fun ω => min 1 ‖J ω‖ₑ) P :=
    aemeasurable_const.min (hj.aemeasurable hs.1).eNorm
  have hc : 1 + ‖σ‖ₑ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  calc
    _ ≤ ∫⁻ ω, min 1 ‖J ω‖ₑ + (1 + ‖σ‖ₑ) * min 1 ‖G ω‖ₑ ∂P := by
      apply lintegral_mono_ae
      filter_upwards [he] with ω hω
      rw [hω]
      exact cap_bound σ _ _
    _ ≤ _ := by
      rw [lintegral_add_left' hm,lintegral_const_mul' _ _ hc]
      refine add_le_add (integral_mean_le hs hb hj) (mul_le_mul' le_rfl ?_)
      exact le_iSup_of_le F (le_iSup_of_le hs (le_iSup_of_le hb
        (le_iSup_of_le G (le_iSup_of_le hg le_rfl))))

private theorem probability_sum {X Y : ℕ → Ω → ℝ}
    (hx : TendstoInMeasure P X atTop I) (hy : TendstoInMeasure P Y atTop J) :
    TendstoInMeasure P (fun n ω => X n ω + σ * Y n ω) atTop
      (fun ω => I ω + σ * J ω) := by
  have hz : TendstoInMeasure P (fun n ω => -σ * Y n ω) atTop (fun ω => -σ * J ω) := by
    rw [tendstoInMeasure_iff_norm] at hy ⊢
    intro ε hε
    have hc : 0 < ‖σ‖ + 1 := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hy _ (div_pos hε hc)) (fun _ => bot_le) (fun n => measure_mono ?_)
    intro ω h
    simp only [mem_ofPred_eq,← mul_sub,norm_mul,norm_neg] at h ⊢
    rw [div_le_iff₀ hc,mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  have hl := tendstoInMeasure_sub_real hx hz
  simpa only [Pi.sub_def,neg_mul,sub_neg_eq_add] using hl

theorem mixed_extension (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) {J G : Ω → ℝ}
    (hj : ξ.IsIntegral H J) (hg : W.rule.Extension H G) :
    (W.mixedRule σ).Extension H (fun ω => J ω + σ * G ω) := by
  obtain ⟨S,hs,hb,ht⟩ := ξ.simple_approximation hp
  choose X hx using fun n => ξ.simple_exists _ (hs n)
  choose Y hy using fun n => W.exists_integral (hs n).1 (hs n).finite_energy
  obtain ⟨hgmean,Z,hZ⟩ := W.local_approximation hp he hs hb ht hy
  have hzext : W.rule.Extension H Z := by
    refine ⟨S,Y,hs,hy,?_,hZ⟩
    simpa only [fun n => W.rule.outerMean_eq (hp.sub (hs n).1)] using hgmean
  have hjmean : Tendsto (fun n => ξ.daniellMean (H - S n)) atTop (𝓝 0) :=
    dominated_mean_limit hp hj.1 hb (fun z => by
      simpa only [Pi.sub_apply,sub_self] using (tendsto_const_nhds (x := H z)).sub (ht z))
  have hjlim : TendstoInMeasure P X atTop J := by
    refine ((extension_iff_integral hp).mpr hj).tendsto hp
      (fun n => simple_value_iff.mpr ⟨hs n,hx n⟩) ?_
    simpa only [fun n => outerMean_eq (hp.sub (hs n).1)] using hjmean
  refine ⟨S,fun n ω => X n ω + σ * Y n ω,hs,
    fun n => ⟨X n,Y n,hx n,hy n,EventuallyEq.rfl⟩,?_,
    probability_sum σ hjlim (hZ.congr_right (hzext.unique hg hp))⟩
  have hc : 1 + ‖σ‖ₑ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,eNorm_ne_top⟩
  have hlim := hjmean.add (ENNReal.Tendsto.const_mul hgmean (.inr hc))
  rw [mul_zero,add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => ?_)
  rw [SimpleRule.outerMean_eq _ (hp.sub (hs n).1)]
  exact W.mixed_mean_le σ _

theorem mixed_extension_iff (hp : ξ.Predictable H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) {J G : Ω → ℝ}
    (hj : ξ.IsIntegral H J) (hg : W.rule.Extension H G) :
    (W.mixedRule σ).Extension H I ↔ I =ᵐ[P] (fun ω => J ω + σ * G ω) := by
  have h := W.mixed_extension σ hp he hj hg
  refine ⟨fun hi => hi.unique h hp,fun hi => ?_⟩
  obtain ⟨S,K,hs,hk,hm,ht⟩ := h
  exact ⟨S,K,hs,hk,hm,ht.congr_right hi.symm⟩

/-- Joint pathwise integrability of the Lévy part and the Gaussian
quadratic energy suffices for a common Daniell extension. -/
theorem exists_mixed (hp : ξ.Predictable H) (ha : ξ.admissible H)
    (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) :
    ∃ I, (W.mixedRule σ).Extension H I := by
  obtain ⟨J,hj⟩ := integral_exists hp ha
  obtain ⟨G,hg⟩ := W.extension_of_finite_pathEnergy hp he
  exact ⟨_,W.mixed_extension σ hp he hj hg⟩

theorem mixed_zero_value (hs : ξ.SimpleField H) :
    (W.mixedRule 0).value H I ↔ ξ.IsIntegral H I := by
  constructor
  · rintro ⟨J,G,hj,_,he⟩
    have h : I =ᵐ[P] J := by simpa using he
    exact ⟨hj.1,hj.2.congr_right h.symm⟩
  · intro h
    obtain ⟨G,hg⟩ := W.exists_integral hs.1 hs.finite_energy
    exact ⟨I,G,h,hg,by simp⟩

theorem mixed_zero_mean (G : Field d Ω) : (W.mixedRule 0).mean G = ξ.daniellMean G := by
  unfold SimpleRule.mean daniellMean
  refine iSup_congr fun F => iSup_congr fun hf => iSup_congr fun _ => iSup_congr fun I => ?_
  rw [W.mixed_zero_value hf]

/-- A zero Gaussian coefficient recovers the original extension even
for fields whose Gaussian energy is infinite. -/
theorem mixed_zero_extension (hp : ξ.Predictable H) :
    (W.mixedRule 0).Extension H I ↔ ξ.Extension H I := by
  have ho (G : Field d Ω) : (W.mixedRule 0).outerMean G = ξ.levyRule.outerMean G := by
    simp only [SimpleRule.outerMean,W.mixed_zero_mean]
    rfl
  rw [← levyRule_extension hp]
  constructor
  · rintro ⟨S,K,hs,hk,hm',ht⟩
    exact ⟨S,K,hs,fun n => (W.mixed_zero_value (hs n)).mp (hk n),
      by simpa only [ho] using hm',ht⟩
  · rintro ⟨S,K,hs,hk,hm',ht⟩
    exact ⟨S,K,hs,fun n => (W.mixed_zero_value (hs n)).mpr (hk n),
      by simpa only [ho] using hm',ht⟩

/-- Drift, jump and Gaussian terms in a single sufficient condition.
The scaling leaves the pure-jump domain unchanged at σ = 0. -/
theorem exists_mixed_scaled (hp : ξ.Predictable H)
    (h : ∀ᵐ ω ∂P, (∫⁻ y, ξ.characteristic (H (y,ω)) +
      ‖σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞) :
    ∃ I, (W.mixedRule σ).Extension H I := by
  have ha : ξ.admissible H :=
    h.mono fun _ hw => ne_top_of_le_ne_top hw (lintegral_mono fun _ => le_self_add)
  by_cases hz : σ = 0
  · subst σ
    obtain ⟨I,hi⟩ := extension_exists hp ha
    exact ⟨I,(W.mixed_zero_extension hp).mpr hi⟩
  apply W.exists_mixed σ hp ha
  filter_upwards [h] with ω hw
  have hf : (∫⁻ y, ‖σ * H (y,ω)‖ₑ ^ (2:ℝ) ∂base d) ≠ ∞ :=
    ne_top_of_le_ne_top hw (lintegral_mono fun _ => le_add_self)
  simp only [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num),
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
      (show (0:ℝ) ≤ 2 by norm_num) eNorm_ne_top)] at hf
  change ‖σ‖ₑ ^ (2:ℝ) * pathEnergy H ω ≠ ∞ at hf
  intro ht
  apply hf
  rw [ht,ENNReal.mul_top]
  simp [hz]

end LevyIntegration.Noise.GaussianWhite
