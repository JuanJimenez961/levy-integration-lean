module

public import LevyIntegration.Variance.Covariance
public import LevyIntegration.Algebra.Linear
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# White integration as a continuous linear operator

The domain consists of space-time L² classes with a predictable representative.
All representatives give the same L² random variable.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {H G : Field d Ω} {I : Ω → ℝ}

/-- Square integrable classes admitting a predictable version. -/
def predictableL2 (ξ : Noise d P) : Submodule ℝ (Lp ℝ 2 ((base d).prod P)) where
  carrier := {f | ∃ H, ξ.Predictable H ∧ H =ᵐ[(base d).prod P] f}
  zero_mem' := ⟨0, ξ.simpleField_zero.1, (Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro f g ⟨H,hH,he⟩ ⟨G,hG,hg⟩
    exact ⟨H + G, hH.add hG, (he.add hg).trans (Lp.coeFn_add f g).symm⟩
  smul_mem' := by
    rintro c f ⟨H,hH,he⟩
    exact ⟨c • H, hH.smul c, (he.const_smul c).trans (Lp.coeFn_smul c f).symm⟩

private theorem l2_energy {f : Lp ℝ 2 ((base d).prod P)} (hp : ξ.Predictable H)
    (he : H =ᵐ[(base d).prod P] f) : fieldEnergy H P ≠ ∞ := by
  let _ := ξ.isProbability
  exact (fieldEnergy_ne_top_iff hp.measurable).mpr ((Lp.memLp f).ae_eq he.symm)

theorem White.l2_exists (hw : ξ.White) (f : ξ.predictableL2) :
    ∃ J : Lp ℝ 2 P, ∀ H, ξ.Predictable H → H =ᵐ[(base d).prod P] f.val →
      ξ.IsIntegral H J := by
  obtain ⟨G,hG,hg⟩ := f.property
  have hE := l2_energy hG hg
  obtain ⟨K,_,hk,_⟩ := hw.exists_integral hG hE
  have hm := hw.memLp hG hE hk
  refine ⟨hm.toLp K, fun H hp he => ?_⟩
  obtain ⟨J,_,hj,_⟩ := hw.exists_integral hp (l2_energy hp he)
  have h := hj.congr_ae hk hp hG (he.trans hg.symm)
  exact ⟨hj.1, hj.2.congr (fun _ => EventuallyEq.rfl) (h.trans hm.coeFn_toLp.symm)⟩

def White.l2Map (hw : ξ.White) : ξ.predictableL2 →ₗ[ℝ] Lp ℝ 2 P where
  toFun f := (hw.l2_exists f).choose
  map_add' f g := by
    obtain ⟨H,hH,he⟩ := f.property
    obtain ⟨G,hG,hg⟩ := g.property
    have hi := (hw.l2_exists f).choose_spec H hH he
    have hj := (hw.l2_exists g).choose_spec G hG hg
    have hk := (hw.l2_exists (f+g)).choose_spec (H+G) (hH.add hG)
      ((he.add hg).trans (Lp.coeFn_add f.val g.val).symm)
    exact Lp.ext ((tendstoInMeasure_ae_unique hk.2 (hi.add hj hH hG).2).trans
      (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    obtain ⟨H,hH,he⟩ := f.property
    have hi := (hw.l2_exists f).choose_spec H hH he
    have hk := (hw.l2_exists (c • f)).choose_spec (c • H) (hH.smul c)
      ((he.const_smul c).trans (Lp.coeFn_smul c f.val).symm)
    exact Lp.ext ((tendstoInMeasure_ae_unique hk.2 (hi.smul hH c).2).trans
      (Lp.coeFn_smul _ _).symm)

private theorem norm_sq_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

theorem White.l2_norm (hw : ξ.White) (f : ξ.predictableL2) :
    ‖hw.l2Map f‖ = Real.sqrt ξ.variance.toReal * ‖f‖ := by
  obtain ⟨H,hH,he⟩ := f.property
  have hi : ξ.IsIntegral H (hw.l2Map f) := (hw.l2_exists f).choose_spec H hH he
  have hs : ‖hw.l2Map f‖^2 = ξ.variance.toReal * ‖f.val‖^2 := by
    rw [norm_sq_real, norm_sq_real, hw.second_moment hH (l2_energy hH he) hi]
    congr 1
    exact integral_congr_ae (he.pow_const 2)
  have ht := congrArg Real.sqrt hs
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul ENNReal.toReal_nonneg,
    Real.sqrt_sq (norm_nonneg _)] at ht
  exact ht

/-- The white integral takes values in L² of the underlying probability space. -/
def White.integralL2 (hw : ξ.White) : ξ.predictableL2 →L[ℝ] Lp ℝ 2 P :=
  hw.l2Map.mkContinuous (Real.sqrt ξ.variance.toReal) fun f => (hw.l2_norm f).le

theorem White.integralL2_eq (hw : ξ.White) (f : ξ.predictableL2)
    (hp : ξ.Predictable H) (he : H =ᵐ[(base d).prod P] f.val) :
    ξ.IsIntegral H (hw.integralL2 f) :=
  (hw.l2_exists f).choose_spec H hp he

theorem White.norm_integralL2 (hw : ξ.White) (f : ξ.predictableL2) :
    ‖hw.integralL2 f‖ = Real.sqrt ξ.variance.toReal * ‖f‖ :=
  hw.l2_norm f

end LevyIntegration.Noise
