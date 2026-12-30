module

public import LevyIntegration.Gaussian.Construction
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Itô isometry from a filtered isonormal Gaussian process

Only deterministic L² inputs occur in the process. Their Gaussian
marginals, linearity and independence from the past imply the conditional
covariance used to integrate arbitrary predictable fields.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P}

/-- A linear family on deterministic test classes. Adaptedness and
independence refer only to the time support of deterministic tests. -/
structure Isonormal (ξ : Noise d P) where
  W : Lp ℝ 2 (base d) →ₗ[ℝ] Lp ℝ 2 P
  law : ∀ x, P.map (W x) = gaussianReal 0 (Real.toNNReal (‖x‖ ^ 2))
  past : ∀ (s : ℝ≥0) x, (∀ᵐ y ∂base d, (s:ℝ) < y.1 → x y = 0) →
    AEStronglyMeasurable[ξ.F s] (W x) P
  future : ∀ (s : ℝ≥0) x, (∀ᵐ y ∂base d, y.1 ≤ (s:ℝ) → x y = 0) →
    ∀ Z : Ω → ℝ, Measurable[ξ.F s] Z → IndepFun Z (W x) P

namespace Isonormal

variable (D : ξ.Isonormal) {f g : ST d → ℝ} {s : ℝ≥0} {A : Set Ω}

open Classical in
/-- Evaluation on functions, using the zero class outside the L² domain. -/
def eval (f : ST d → ℝ) :=
  D.W (if h : MemLp f 2 (base d) then h.toLp f else 0)

theorem eval_eq (hf : MemLp f 2 (base d)) : D.eval f = D.W (hf.toLp f) := by
  rw [eval,dite_eq_left hf]

theorem eval_add (hf : MemLp f 2 (base d)) (hg : MemLp g 2 (base d)) :
    D.eval (f+g) = D.eval f + D.eval g := by
  rw [D.eval_eq (hf.add hg), MemLp.toLp_add, map_add, D.eval_eq hf, D.eval_eq hg]

theorem eval_law (hf : MemLp f 2 (base d)) :
    P.map (D.eval f) = gaussianReal 0 (Real.toNNReal (∫ z, f z ^ 2 ∂base d)) := by
  rw [D.eval_eq hf,D.law,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,← sq]
  congr 2
  exact integral_congr_ae (hf.coeFn_toLp.pow_const 2)

theorem eval_mean (hf : MemLp f 2 (base d)) : (∫ ω, D.eval f ω ∂P) = 0 := by
  have hm := (Lp.memLp (D.eval f)).aestronglyMeasurable.aemeasurable
  have h := integral_map hm (f := fun y : ℝ => y) measurable_id'.aestronglyMeasurable
  rw [D.eval_law hf,integral_id_gaussianReal] at h
  exact h.symm

theorem eval_sq (hf : MemLp f 2 (base d)) :
    (∫ ω, D.eval f ω ^ 2 ∂P) = ∫ z, f z ^ 2 ∂base d := by
  have h := variance_fun_id_gaussianReal (μ := 0)
    (v := Real.toNNReal (∫ z, f z ^ 2 ∂base d))
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal,
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _),← D.eval_law hf,
    integral_map (Lp.memLp _).aestronglyMeasurable.aemeasurable (by fun_prop)] at h
  simpa only [sub_zero] using h

theorem eval_past (hf : MemLp f 2 (base d)) (hs : ∀ y, (s:ℝ) < y.1 → f y = 0) :
    AEStronglyMeasurable[ξ.F s] (D.eval f) P := by
  rw [D.eval_eq hf]
  exact D.past s _ (hf.coeFn_toLp.mono fun y hy h => hy.trans (hs y h))

theorem eval_independent (hf : MemLp f 2 (base d))
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0)
    {Z : Ω → ℝ} (hZ : Measurable[ξ.F s] Z) : IndepFun Z (D.eval f) P := by
  rw [D.eval_eq hf]
  refine D.future s _ ?_ _ hZ
  filter_upwards [hf.coeFn_toLp,Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioi)] with y hy hp
  exact fun h => hy.trans (hs y hp h)

private theorem factor (hf : MemLp f 2 (base d))
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0)
    {Z : Ω → ℝ} (hZ : Measurable[ξ.F s] Z)
    (u : ℝ → ℝ) (hu : Measurable u) :
    (∫ ω, Z ω * u (D.eval f ω) ∂P) =
      (∫ ω, Z ω ∂P) * (∫ ω, u (D.eval f ω) ∂P) := by
  have hi := (D.eval_independent hf hs hZ).comp measurable_id hu
  have hz : AEStronglyMeasurable Z P := (hZ.mono (ξ.F.le s) le_rfl).aestronglyMeasurable
  have hm := (hu.comp_aemeasurable (Lp.memLp (D.eval f)).aestronglyMeasurable.aemeasurable)
  exact hi.integral_mul_eq_mul_integral hz hm.aestronglyMeasurable

private theorem on_event (ha : MeasurableSet[ξ.F s] A) (hf : MemLp f 2 (base d))
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0)
    (u : ℝ → ℝ) (hu : Measurable u) :
    (∫ ω in A, u (D.eval f ω) ∂P) = (∫ ω, u (D.eval f ω) ∂P) * P.real A := by
  let Z := A.indicator (fun _ => (1:ℝ))
  have hz : Measurable[ξ.F s] Z := measurable_const.indicator ha
  have h := D.factor hf hs hz u hu
  have hm := ξ.F.le _ _ ha
  unfold Z at h
  simp_rw [← indicator_mul_left A (fun _ => (1:ℝ)) (fun ω => u (D.eval f ω)),
    one_mul,integral_indicator hm,integral_const,smul_eq_mul,mul_one] at h
  rw [h,Measure.real,Measure.restrict_apply_univ,mul_comm]
  rfl


private theorem polarize {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ z, (u z + v z)^2 ∂μ) = (∫ z, u z ^ 2 ∂μ) + (∫ z, v z ^ 2 ∂μ) +
      2 * (∫ z, u z * v z ∂μ) := by
  have he (z) : (u z + v z)^2 = u z ^ 2 + v z ^ 2 + 2 * (u z * v z) := by ring
  simp_rw [he]
  have ha : Integrable (fun z => u z ^ 2 + v z ^ 2) μ := hu.integrable_sq.add hv.integrable_sq
  have hb : Integrable (fun z => 2 * (u z * v z)) μ := (hu.integrable_mul hv).const_mul (2:ℝ)
  rw [integral_add ha hb,
    integral_add hu.integrable_sq hv.integrable_sq,integral_const_mul]

private theorem future_mixed (ha : MeasurableSet[ξ.F s] A) (hf : MemLp f 2 (base d))
    (hg : MemLp g 2 (base d)) (hfs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0)
    (hgs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → g y = 0) :
    (∫ ω in A, D.eval f ω * D.eval g ω ∂P) = (∫ z, f z * g z ∂base d) * P.real A := by
  have hsq {u : ST d → ℝ} (hu : MemLp u 2 (base d))
      (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → u y = 0) :
      (∫ ω in A, D.eval u ω ^ 2 ∂P) = (∫ z, u z ^ 2 ∂base d) * P.real A :=
    (D.on_event ha hu hs (fun x => x ^ 2) (by fun_prop)).trans
      (congrArg (· * P.real A) (D.eval_sq hu))
  have h := hsq (hf.add hg) (fun y h₁ h₂ => by
    rw [Pi.add_apply,hfs y h₁ h₂,hgs y h₁ h₂,add_zero])
  have h₁ : (∫ ω in A, D.eval (f+g) ω ^ 2 ∂P) =
      ∫ ω in A, (D.eval f ω + D.eval g ω)^2 ∂P := by
    rw [D.eval_add hf hg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (D.eval f) (D.eval g))] with ω hω
    rw [hω,Pi.add_apply]
  rw [h₁,polarize ((Lp.memLp (D.eval f)).restrict A) ((Lp.memLp (D.eval g)).restrict A),
    hsq hf hfs,hsq hg hgs] at h
  simp only [Pi.add_apply,polarize hf hg] at h
  linarith

private theorem past_future (ha : MeasurableSet[ξ.F s] A) (hf : MemLp f 2 (base d))
    (hg : MemLp g 2 (base d)) (hfs : ∀ y, (s:ℝ) < y.1 → f y = 0)
    (hgs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → g y = 0) :
    (∫ ω in A, D.eval f ω * D.eval g ω ∂P) = 0 := by
  have hm := D.eval_past hf hfs
  have hz := D.factor hg hgs (hm.stronglyMeasurable_mk.measurable.indicator ha)
    id measurable_id
  simp only [id_eq,D.eval_mean hg,mul_zero] at hz
  rw [← integral_indicator (ξ.F.le _ _ ha)]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [hm.ae_eq_mk] with ω hω
  by_cases h : ω ∈ A <;> simp [h,hω]

/-- Only the second test needs to be supported in the future. Split the
first at the observation time and polarize the two future parts. -/
theorem mixed (ha : MeasurableSet[ξ.F s] A) (hf : MemLp f 2 (base d))
    (hg : MemLp g 2 (base d)) (hgs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → g y = 0) :
    (∫ ω in A, D.eval f ω * D.eval g ω ∂P) = (∫ z, f z * g z ∂base d) * P.real A := by
  let U := {z : ST d | z.1 ≤ (s:ℝ)}
  have hu : MeasurableSet U := measurableSet_le measurable_fst measurable_const
  let a := U.indicator f
  let b := Uᶜ.indicator f
  have ha' : MemLp a 2 (base d) := hf.indicator hu.nullMeasurableSet
  have hb' : MemLp b 2 (base d) := hf.indicator hu.compl.nullMeasurableSet
  have hap : ∀ y : ST d, (s:ℝ) < y.1 → a y = 0 := fun _ h =>
    indicator_of_notMem (not_le.mpr h) _
  have hbp : ∀ y : ST d, 0 < y.1 → y.1 ≤ (s:ℝ) → b y = 0 := fun _ _ h =>
    indicator_of_notMem (not_not.mpr h) _
  have he : (∫ z, b z * g z ∂base d) = (∫ z, f z * g z ∂base d) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with z hp
    by_cases hz : z ∈ U
    · simp [hgs z hp hz]
    · rw [show b z = f z from indicator_of_mem hz _]
  have hsum : D.eval f = D.eval a + D.eval b := by
    rw [← D.eval_add ha' hb']
    apply congrArg D.eval
    funext y
    by_cases hy : y ∈ U <;> simp [a,b,hy]
  have hi (u) : Integrable (fun ω => D.eval u ω * D.eval g ω) (P.restrict A) :=
    ((Lp.memLp (D.eval u)).integrable_mul
    (Lp.memLp (D.eval g))).integrableOn (s := A)
  rw [hsum]
  have hh : (∫ ω in A, (D.eval a + D.eval b) ω * D.eval g ω ∂P) =
      ∫ ω in A, D.eval a ω * D.eval g ω + D.eval b ω * D.eval g ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (D.eval a) (D.eval b))] with ω hω
    rw [hω,Pi.add_apply,add_mul]
  rw [hh,integral_add (hi a) (hi b),D.past_future ha ha' hg hap hgs,
    D.future_mixed ha hb' hg hbp hgs,he,zero_add]


/-- Future deterministic increments have zero conditional mean. -/
theorem centered (ha : MeasurableSet[ξ.F s] A) (hf : MemLp f 2 (base d))
    (hs : ∀ y, 0 < y.1 → y.1 ≤ (s:ℝ) → f y = 0) :
    (∫ ω in A, D.eval f ω ∂P) = 0 := by
  simpa only [id_eq,D.eval_mean hf,zero_mul] using D.on_event ha hf hs id measurable_id

/-- Deterministic Gaussian data with the required moments proved by
independence and polarization. -/
def data : ξ.GaussianData where
  W := D.eval
  law _ _ hf := D.eval_law hf
  past _ _ _ hf hs := D.eval_past hf hs
  centered _ _ ha _ _ hf hs := D.centered ha hf hs
  mixed _ _ ha _ _ _ hf _ hg hs := D.mixed ha hf hg hs
  future := by
    intro s A ha f _ hf hs B hB
    let Z := A.indicator (fun _ => (1:ℝ))
    have hz : Measurable[ξ.F s] Z := measurable_const.indicator ha
    have hi := D.eval_independent hf (fun y _ h => hs y h) hz
    have he : Z ⁻¹' {1} = A := by
      ext ω
      by_cases h : ω ∈ A <;> simp [Z,h]
    simpa only [he] using hi.measure_inter_preimage_eq_mul {1} B (measurableSet_singleton _) hB

/-- From an isonormal family on deterministic L² to the full Gaussian
white integral interface on random predictable fields. -/
def toGaussianWhite : ξ.GaussianWhite := D.data.toGaussianWhite

theorem integral_deterministic (hf : Measurable f) (h2 : MemLp f 2 (base d)) :
    D.toGaussianWhite.Integral (deterministic f) (D.W (h2.toLp f)) := by
  let _ := ξ.isProbability
  have h := h2.comp_fst P
  let x : ξ.predictableL2 := ⟨h.toLp _,deterministic f,ξ.deterministic_predictable hf,
    h.coeFn_toLp.symm⟩
  refine ⟨ξ.deterministic_predictable hf,x,h.coeFn_toLp.symm,?_⟩
  change ⇑(D.W (h2.toLp f)) =ᵐ[P] ⇑(D.data.ito x)
  rw [D.data.ito_deterministic x f hf h.coeFn_toLp.symm]
  change ⇑(D.W (h2.toLp f)) =ᵐ[P] ⇑(D.eval f)
  rw [D.eval_eq h2]

end Isonormal
end LevyIntegration.Noise
