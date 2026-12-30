module

public import LevyIntegration.Source.Driver
public import LevyIntegration.Source.Usual

@[expose] public section

/-! # Independent extensions of filtered noise spaces -/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Source

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {s t : ℝ≥0}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    {𝓖 : Filtration ℝ≥0 l} {ν : Measure ℝ}

def joined (𝓕 : Filtration ℝ≥0 m) (𝓖 : Filtration ℝ≥0 l) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Λ)) where
  seq s := (𝓕 s).prod (𝓖 s)
  mono' _ _ h := MeasurableSpace.prod_mono (𝓕.mono h) (𝓖.mono h)
  le' t := MeasurableSpace.prod_mono (𝓕.le t) (𝓖.le t)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem factor_left {A : Set (Ω × Λ)} (ha : MeasurableSet[joined 𝓕 𝓖 s] A)
    {B : Set Ω} (hb : MeasurableSet B)
    (h : ∀ C, MeasurableSet[𝓕 s] C → P (C ∩ B) = P C * P B) :
    P.prod Q (A ∩ Prod.fst ⁻¹' B) = P.prod Q A * P B := by
  have hm := (joined 𝓕 𝓖).le s _ ha
  rw [Measure.prod_apply_symm (hm.inter (measurable_fst hb)),Measure.prod_apply_symm hm,
    ← lintegral_mul_const' _ _ (measure_ne_top P B)]
  refine lintegral_congr fun y => h ((fun x => (x,y)) ⁻¹' A) ?_
  exact (measurable_prodMk_right (m := 𝓕 s) (mβ := 𝓖 s) (y := y)) ha

omit [IsProbabilityMeasure P] in
theorem factor_right {A : Set (Ω × Λ)} (ha : MeasurableSet[joined 𝓕 𝓖 s] A)
    {B : Set Λ} (hb : MeasurableSet B)
    (h : ∀ C, MeasurableSet[𝓖 s] C → Q (C ∩ B) = Q C * Q B) :
    P.prod Q (A ∩ Prod.snd ⁻¹' B) = P.prod Q A * Q B := by
  have hm := (joined 𝓕 𝓖).le s _ ha
  rw [Measure.prod_apply (hm.inter (measurable_snd hb)),Measure.prod_apply hm,
    ← lintegral_mul_const' _ _ (measure_ne_top Q B)]
  refine lintegral_congr fun x => h (Prod.mk x ⁻¹' A) ?_
  exact (measurable_prodMk_left (m := 𝓕 s) (mβ := 𝓖 s) (x := x)) ha

def PoissonDriver.left (D : PoissonDriver d P 𝓕 ν) (𝓖 : Filtration ℝ≥0 l)
    (Q : Measure Λ) [IsProbabilityMeasure Q] : PoissonDriver d (P.prod Q) (joined 𝓕 𝓖) ν where
  N := D.N ∘ Prod.fst
  measurable := D.measurable.comp measurable_fst
  positiveTimes := measurePreserving_fst.quasiMeasurePreserving.ae D.positiveTimes
  adapted s B hb hs := (D.adapted s B hb hs).comp
    (show Measurable[joined 𝓕 𝓖 s,𝓕 s] Prod.fst from @measurable_fst Ω Λ (𝓕 s) (𝓖 s))
  future s A ha n C hm hd hs hf k := by
    change P.prod Q (A ∩ Prod.fst ⁻¹' D.hits C k) = _
    rw [← D.hits_prob hm hd hs hf k]
    refine factor_left ha (D.hits_measurable hm k) fun E he => ?_
    rw [D.hits_prob hm hd hs hf k]
    exact D.future s E he n C hm hd hs hf k

def GaussianDriver.right (D : GaussianDriver d Q 𝓖) (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] : GaussianDriver d (P.prod Q) (joined 𝓕 𝓖) where
  samples := D.samples ∘ Prod.snd
  distribution := D.distribution.comp measurePreserving_snd
  past s x hx := (D.past s x hx).comp
    (show Measurable[joined 𝓕 𝓖 s,𝓖 s] Prod.snd from @measurable_snd Ω Λ (𝓕 s) (𝓖 s))
  future s x hx A ha B hb := by
    let E := (fun ω => D.samples ω x) ⁻¹' B
    have hE : MeasurableSet E := ((measurable_pi_apply x).comp D.distribution.measurable) hb
    change P.prod Q (A ∩ Prod.snd ⁻¹' E) = P.prod Q A * P.prod Q (Prod.snd ⁻¹' E)
    rw [measurePreserving_snd.measure_preimage hE.nullMeasurableSet]
    exact factor_right ha hE fun _ he => D.future s x hx _ he B hb

end LevyIntegration.Source
