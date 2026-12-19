module

public import LevyIntegration.DaniellCriterion
public import LevyIntegration.NullTransfer
public import Mathlib.MeasureTheory.Function.AEEqFun

@[expose] public section

/-!
# Real linearity on the full predictable domain

First dominate a scalar multiple by an integer multiple. This preserves
admissibility without estimating the truncation correction for large scalars.
For the identity of the integral values, use the same simple approximants for
the two integrands, apply real linearity on simple fields, and pass to the
limit in probability. The derived linear map takes values modulo almost sure
equality and respects equality of predictable fields almost everywhere.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {I J : Ω → ℝ}

/-- Every representative of an integral of a predictable field is measurable
up to a null set. -/
theorem IsIntegral.aemeasurable (hi : ξ.IsIntegral H I) (hp : ξ.Predictable H) :
    AEMeasurable I P := by
  obtain ⟨_, hm, hj⟩ := integral_exists_measurable hp hi.1
  exact hm.congr (tendstoInMeasure_ae_unique hj.2 hi.2)

/-- A predictable integrand can be replaced by any predictable version that
agrees almost everywhere for the product of space-time measure and probability. -/
theorem IsIntegral.congr_ae (hi : ξ.IsIntegral H I) (hj : ξ.IsIntegral G J)
    (hp : ξ.Predictable H) (hq : ξ.Predictable G) (he : H =ᵐ[(base d).prod P] G) :
    I =ᵐ[P] J :=
  hi.congr hj he (ξ.null_transfer _ _ hp hq he)

theorem admissible_smul (hp : ξ.Predictable H) (ha : ξ.admissible H) (c : ℝ) :
    ξ.admissible (c • H) := by
  obtain ⟨_, hi⟩ := integral_exists hp ha
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  apply ξ.admissible_mono (hi.int_smul hp (n : ℤ)).1
  intro z
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (le_abs_self _)) (abs_nonneg _)

/-- Homogeneity for arbitrary real scalars, with only almost sure finiteness
of the integrated characteristic. -/
theorem IsIntegral.smul (hi : ξ.IsIntegral H I) (hp : ξ.Predictable H) (c : ℝ) :
    ξ.IsIntegral (c • H) (c • I) := by
  have hp' := hp.smul c
  obtain ⟨J,hj⟩ := integral_exists hp' (admissible_smul hp hi.1 c)
  obtain ⟨S,hs,hb,ht⟩ := ξ.simple_approximation hp
  choose X hx using fun n => ξ.simple_exists _ (hs n)
  have h₁ := dominated_limit hp hi.1 (fun j => hp.sub (hs j).1)
    (fun j => ξ.linear hp (hs j).1 hi (hx j)) hb (fun z => by
      simpa using (tendsto_const_nhds (x := H z)).sub (ht z))
  have h₂ := dominated_limit hp' hj.1 (fun j => hp'.sub ((hs j).smul c).1)
    (fun j => ξ.linear hp' ((hs j).smul c).1 hj
      ((hs j).isIntegral_smul (hx j) ξ.simple_exists ξ.simple_continuity c))
    (fun j z => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb j z) (abs_nonneg _))
    (fun z => by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_self] using
        (tendsto_const_nhds (x := c * H z)).sub ((ht z).const_mul c))
  obtain ⟨u,hu,ha⟩ := h₁.exists_seq_tendsto_ae
  obtain ⟨v,hv,hb'⟩ := (h₂.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨hj.1, hj.2.congr (fun _ => EventuallyEq.rfl) ?_⟩
  filter_upwards [ha, hb'] with ω hω hω'
  have h : Tendsto (fun n => c * (I ω - X (u n) ω)) atTop (𝓝 0) := by
    simpa using hω.const_mul c
  have h' : Tendsto (fun n => J ω - c * X (u (v n)) ω) atTop (𝓝 0) := hω'
  have hlim := h'.sub (h.comp hv.tendsto_atTop)
  have he : Tendsto (fun _ : ℕ => J ω - c * I ω) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_sub, sub_sub_sub_cancel_right, sub_zero] using hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)

/-- The vector space of integrable predictable fields. -/
def integrableFields (ξ : Noise d P) : Submodule ℝ (Field d Ω) where
  carrier := {H | ξ.Predictable H ∧ ξ.admissible H}
  zero_mem' := ⟨ξ.simpleField_zero.1, ξ.isIntegral_zero.1⟩
  add_mem' := by
    rintro H G ⟨hp,ha⟩ ⟨hq,hb⟩
    obtain ⟨_,hi⟩ := integral_exists hp ha
    obtain ⟨_,hj⟩ := integral_exists hq hb
    exact ⟨hp.add hq, (hi.add hj hp hq).1⟩
  smul_mem' := by
    rintro c H ⟨hp,ha⟩
    exact ⟨hp.smul c, admissible_smul hp ha c⟩

theorem mem_integrableFields : H ∈ ξ.integrableFields ↔ ξ.Predictable H ∧ ξ.admissible H :=
  Iff.rfl

theorem mem_integrableFields_iff_daniell :
    H ∈ ξ.integrableFields ↔ ξ.Predictable H ∧ ξ.DaniellIntegrable H :=
  and_congr_right fun hp => (daniell_integrable_iff hp).symm

/-- The integral value in L⁰(P). The definition never chooses a value outside
the domain of integrable predictable fields. -/
def value (ξ : Noise d P) (H : ξ.integrableFields) : Ω →ₘ[P] ℝ :=
  let h := integral_exists_measurable H.property.1 H.property.2
  AEEqFun.mk h.choose h.choose_spec.1.aestronglyMeasurable

theorem isIntegral_value (ξ : Noise d P) (H : ξ.integrableFields) :
    ξ.IsIntegral H.val (ξ.value H) := by
  let h := integral_exists_measurable H.property.1 H.property.2
  exact ⟨H.property.2, h.choose_spec.2.2.congr (fun _ => EventuallyEq.rfl)
    (AEEqFun.coeFn_mk h.choose h.choose_spec.1.aestronglyMeasurable).symm⟩

/-- Stochastic integration as an ℝ-linear map into L⁰(P). -/
def integralLinear (ξ : Noise d P) : ξ.integrableFields →ₗ[ℝ] (Ω →ₘ[P] ℝ) where
  toFun := ξ.value
  map_add' H G := by
    apply AEEqFun.ext
    exact (tendstoInMeasure_ae_unique (ξ.isIntegral_value (H + G)).2
      ((ξ.isIntegral_value H).add (ξ.isIntegral_value G) H.property.1 G.property.1).2).trans
      (AEEqFun.coeFn_add _ _).symm
  map_smul' c H := by
    apply AEEqFun.ext
    exact (tendstoInMeasure_ae_unique (ξ.isIntegral_value (c • H)).2
      ((ξ.isIntegral_value H).smul H.property.1 c).2).trans (AEEqFun.coeFn_smul _ _).symm

theorem isIntegral_integralLinear (ξ : Noise d P) (H : ξ.integrableFields) :
    ξ.IsIntegral H.val (ξ.integralLinear H) :=
  ξ.isIntegral_value H

theorem integralLinear_congr {F G : ξ.integrableFields}
    (he : F.val =ᵐ[(base d).prod P] G.val) :
    ξ.integralLinear F = ξ.integralLinear G :=
  AEEqFun.ext ((ξ.isIntegral_value F).congr_ae (ξ.isIntegral_value G)
    F.property.1 G.property.1 he)

end LevyIntegration.Noise
