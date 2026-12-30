module

public import LevyIntegration.Gaussian.White
public import LevyIntegration.Variance.Colored.Basic

@[expose] public section

/-! # Daniell identification for white and spatially colored Gaussian integrals -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}
    {κ : Space d → ℝ}

private theorem simple_limit (hp : ξ.Predictable H) (he : fieldEnergy H P ≠ ∞)
    {S : ℕ → Field d Ω} (hs : ∀ n, ξ.SimpleField (S n))
    (hb : ∀ n z, |H z - S n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => S n z) atTop (𝓝 (H z))) :
    Tendsto (fun n => eLpNorm (H - S n) 2 ((base d).prod P)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  rw [fieldEnergy_prod hp.measurable] at he
  have hm n := (hp.sub (hs n).1).measurable
  have h : Tendsto (fun n => ∫⁻ z, ‖(H - S n) z‖ₑ ^ (2:ℝ) ∂(base d).prod P)
      atTop (𝓝 (∫⁻ _ : ST d × Ω, (0:ℝ≥0∞) ∂(base d).prod P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun z => ‖H z‖ₑ ^ (2:ℝ))
      (fun n => (hm n).eNorm.pow_const _) (fun n => ae_of_all _ fun z => ?_) he
      (ae_of_all _ fun z => ?_)
    · apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb n z)
    · simpa only [Pi.sub_apply,sub_self,eNorm_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
        using (tendsto_const_nhds.sub (ht z) (a := H z)).eNorm.ennrpow_const (2:ℝ)
  rw [lintegral_zero] at h
  have hnorm n : eLpNorm (H-S n) 2 ((base d).prod P) =
      (∫⁻ z, ‖(H-S n) z‖ₑ ^ (2:ℝ) ∂(base d).prod P) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hm n).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [hnorm]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
    using h.ennrpow_const (1/2:ℝ)

/-- Identification on finite expected energy. The extension uses only
simple values and convergence in probability. -/
theorem extension_iff (W : ξ.GaussianWhite) (hp : ξ.Predictable H)
    (he : fieldEnergy H P ≠ ∞) : W.rule.Extension H I ↔ W.Integral H I := by
  have forward {X} (hi : W.Integral H X) : W.rule.Extension H X := by
    obtain ⟨S,hs,hb,ht⟩ := ξ.simple_approximation hp
    choose K hk using fun n => W.exists_integral (hs n).1 (hs n).finite_energy
    have hl := simple_limit hp he hs hb ht
    refine ⟨S,K,hs,hk,?_,?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
        (fun _ => bot_le) (fun n => ?_)
      rw [SimpleRule.outerMean_eq _ (hp.sub (hs n).1)]
      exact W.mean_le _
    · apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
      refine hl.congr fun n => ?_
      rw [← (hi.sub (hk n)).isometry,eLpNorm_sub_comm]
  refine ⟨fun h => ?_,forward⟩
  obtain ⟨X,hx⟩ := W.exists_integral hp he
  obtain ⟨hp',x,hx',hv⟩ := hx
  exact ⟨hp',x,hx',(h.unique (forward ⟨hp',x,hx',hv⟩) hp).trans hv⟩

theorem Integral.covariance (hi : W.Integral H I) (hj : W.Integral G J) :
    (∫ ω, I ω * J ω ∂P) = ∫ z, H z * G z ∂(base d).prod P := by
  obtain ⟨_,h,hh,hi⟩ := hi
  obtain ⟨_,k,hk,hj⟩ := hj
  have he := W.op.inner_map_map h k
  change inner ℝ (W.op h) (W.op k) = inner ℝ h.val k.val at he
  rw [L2.inner_def,L2.inner_def] at he
  simp only [Real.inner_apply] at he
  exact (integral_congr_ae (hi.mul hj)).trans (he.trans (integral_congr_ae (hh.mul hk)).symm)

/-- Physical-space input with the Daniell tests taken after convolution. -/
def ColoredIntegral (W : ξ.GaussianWhite) (κ : Space d → ℝ) (H : Field d Ω) (I : Ω → ℝ) : Prop :=
  ξ.ColorDomain κ H ∧ W.rule.Extension (color κ H) I

theorem colored_iff (W : ξ.GaussianWhite) (hd : ξ.ColorDomain κ H) :
    W.ColoredIntegral κ H I ↔ W.Integral (color κ H) I :=
  ⟨fun hi => (W.extension_iff hd.transformed hd.energy).mp hi.2,
    fun hi => ⟨hd,(W.extension_iff hd.transformed hd.energy).mpr hi⟩⟩

theorem exists_colored (W : ξ.GaussianWhite) (hd : ξ.ColorDomain κ H) :
    ∃ I, W.ColoredIntegral κ H I := by
  obtain ⟨X,hx⟩ := W.exists_integral hd.transformed hd.energy
  exact ⟨X,(W.colored_iff hd).mpr hx⟩

theorem ColoredIntegral.unique (hi : W.ColoredIntegral κ H I)
    (hj : W.ColoredIntegral κ H J) : I =ᵐ[P] J :=
  hi.2.unique hj.2 hi.1.transformed

theorem ColoredIntegral.covariance (hi : W.ColoredIntegral κ H I)
    (hj : W.ColoredIntegral κ G J) :
    (∫ ω, I ω * J ω ∂P) = ∫ z, color κ H z * color κ G z ∂(base d).prod P :=
  ((W.colored_iff hi.1).mp hi).covariance ((W.colored_iff hj.1).mp hj)

theorem ColoredIntegral.gaussian {f : ST d → ℝ}
    (hi : W.ColoredIntegral κ (deterministic f) I)
    (hf : Measurable f) :
    let g := fun z : ST d => spatial κ (fun x => f (z.1,x)) z.2
    P.map I = gaussianReal 0 (Real.toNNReal (∫ z, g z ^ 2 ∂base d)) := by
  intro g
  have hm : Measurable (fun p : ST d × Space d => f (p.1.1,p.2) * κ (p.1.2 - p.2)) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hi.1.kernel.comp (measurable_fst.snd.sub measurable_snd))
  have hg : Measurable g := hm.stronglyMeasurable.integral_prod_right'.measurable
  exact Integral.gaussian (W := W) ((W.colored_iff hi.1).mp hi) hg

end LevyIntegration.Noise.GaussianWhite
