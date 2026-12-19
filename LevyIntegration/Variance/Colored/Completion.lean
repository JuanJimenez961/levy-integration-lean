module

public import LevyIntegration.Variance.Colored.Basic
public import LevyIntegration.Variance.Operator
public import LevyIntegration.Variance.Extension

@[expose] public section

/-!
# The completed space of colored integrands

Identify fields whose spatial transforms agree almost everywhere. The norm
of a class is the L² norm of its transform. The completed space is realized
as a closed subspace of the ambient L² space. The white integral restricts
to the transformed fields, then extends by continuity.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {κ : Space d → ℝ} {H G : Field d Ω} {I J : Ω → ℝ}

theorem ColorDomain.smul (h : ξ.ColorDomain κ H) (c : ℝ) :
    ξ.ColorDomain κ (c • H) := by
  let _ := ξ.isProbability
  refine ⟨h.kernel, h.predictable.smul c, ?_, ?_⟩
  · filter_upwards [h.convolution] with z hz
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hz.const_mul c
  · rw [color_smul]
    exact (fieldEnergy_ne_top_iff (h.transformed.smul c).measurable).mpr
      (((fieldEnergy_ne_top_iff h.transformed.measurable).mp h.energy).const_smul c)

theorem ColoredIntegral.smul (hi : ξ.ColoredIntegral κ H I) (c : ℝ) :
    ξ.ColoredIntegral κ (c • H) (c • I) := by
  refine ⟨hi.white, hi.domain.smul c, ?_⟩
  rw [color_smul]
  exact hi.value.smul hi.domain.transformed c

theorem ColoredIntegral.add (hi : ξ.ColoredIntegral κ H I) (hj : ξ.ColoredIntegral κ G J) :
    ξ.ColoredIntegral κ (H+G) (I+J) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using hi.sub (hj.smul (-1))

/-- Realize the physical integrand as an L² class after spatial convolution. -/
def ColorDomain.transformL2 (h : ξ.ColorDomain κ H) : Lp ℝ 2 ((base d).prod P) :=
  let _ := ξ.isProbability
  ((fieldEnergy_ne_top_iff h.transformed.measurable).mp h.energy).toLp _

theorem ColorDomain.coe_transformL2 (h : ξ.ColorDomain κ H) :
    ⇑h.transformL2 =ᵐ[(base d).prod P] color κ H := by
  let _ := ξ.isProbability
  exact ((fieldEnergy_ne_top_iff h.transformed.measurable).mp h.energy).coeFn_toLp

/-- Finite linear combinations of transformed predictable fields. -/
def colorSpan (ξ : Noise d P) (κ : Space d → ℝ) : Submodule ℝ (Lp ℝ 2 ((base d).prod P)) :=
  Submodule.span ℝ {f | ∃ H, ∃ h : ξ.ColorDomain κ H, h.transformL2 = f}

theorem ColorDomain.mem_colorSpan (h : ξ.ColorDomain κ H) :
    h.transformL2 ∈ ξ.colorSpan κ :=
  Submodule.subset_span ⟨H,h,rfl⟩

theorem colorSpan_le (ξ : Noise d P) (κ : Space d → ℝ) :
    ξ.colorSpan κ ≤ ξ.predictableL2 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨H,h,rfl⟩
  exact ⟨color κ H, h.transformed, h.coe_transformL2.symm⟩

/-- The completion in the norm of the transformed integrand. -/
abbrev colorSpace (ξ : Noise d P) (κ : Space d → ℝ) :=
  (ξ.colorSpan κ).topologicalClosure

def ColorDomain.toColorSpace (h : ξ.ColorDomain κ H) : ξ.colorSpace κ :=
  ⟨h.transformL2, (ξ.colorSpan κ).le_topologicalClosure h.mem_colorSpan⟩

def White.onColorSpan (hw : ξ.White) (κ : Space d → ℝ) :
    ξ.colorSpan κ →L[ℝ] Lp ℝ 2 P :=
  hw.integralL2.comp ((ξ.colorSpan κ).subtypeL.codRestrict ξ.predictableL2
    fun f => ξ.colorSpan_le κ f.property)

/-- Continuous linear stochastic integral on the completed space. -/
def White.coloredL2 (hw : ξ.White) (κ : Space d → ℝ) :
    ξ.colorSpace κ →L[ℝ] Lp ℝ 2 P :=
  extendIntegral (hw.onColorSpan κ)

theorem White.norm_coloredL2 (hw : ξ.White) (f : ξ.colorSpace κ) :
    ‖hw.coloredL2 κ f‖ = Real.sqrt ξ.variance.toReal * ‖f‖ := by
  apply norm_extendIntegral
  intro x
  exact hw.norm_integralL2 ⟨x.val, ξ.colorSpan_le κ x.property⟩

/-- On a physical field, completion recovers precisely the original integral. -/
theorem White.coloredL2_eq (hw : ξ.White) (h : ξ.ColorDomain κ H) :
    ξ.ColoredIntegral κ H (hw.coloredL2 κ h.toColorSpace) := by
  let f : ξ.colorSpan κ := ⟨h.transformL2,h.mem_colorSpan⟩
  have e : hw.coloredL2 κ h.toColorSpace = hw.onColorSpan κ f :=
    extendIntegral_apply (hw.onColorSpan κ) f
  rw [e]
  exact ⟨hw,h,hw.integralL2_eq ⟨f.val,ξ.colorSpan_le κ f.property⟩ h.transformed
    h.coe_transformL2.symm⟩

/-- Every approximating sequence gives the same limit in mean square. -/
theorem White.coloredL2_limit (hw : ξ.White) {F : ℕ → Field d Ω} {Y : ℕ → Ω → ℝ}
    (h : ∀ n, ξ.ColoredIntegral κ (F n) (Y n)) {f : ξ.colorSpace κ}
    (ht : Tendsto (fun n => (h n).domain.toColorSpace) atTop (𝓝 f)) :
    Tendsto (fun n => (h n).memLp.toLp (Y n)) atTop (𝓝 (hw.coloredL2 κ f)) := by
  refine (((hw.coloredL2 κ).continuous.tendsto f).comp ht).congr fun n => ?_
  exact Lp.ext (((hw.coloredL2_eq (h n).domain).unique (h n)).trans
    (h n).memLp.coeFn_toLp.symm)

end LevyIntegration.Noise
