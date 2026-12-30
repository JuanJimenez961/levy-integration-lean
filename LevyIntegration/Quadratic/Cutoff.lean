module

public import LevyIntegration.Quadratic.Atomic
public import LevyIntegration.Quadratic.Marked

@[expose] public section

/-! # Variation of the finite-activity approximations -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem base_time_null (d : ℕ) (t : ℝ) :
    base d (Prod.fst ⁻¹' {t}) = 0 := by
  rw [show Prod.fst ⁻¹' {t} = ({t} ×ˢ (univ : Set (Space d))) from by ext; simp,
    base,Measure.prod_prod,measure_singleton,zero_mul]

theorem timeInterval_toNNReal (t : ℝ) : Ioc 0 (t.toNNReal:ℝ) = Ioc 0 t := by
  rcases le_total 0 t with ht|ht
  · rw [Real.coe_toNNReal t ht]
  · simp [Real.toNNReal_of_nonpos ht,Ioc_eq_empty_of_le ht]

theorem driftPart_eq (ξ : Noise d P) (H : Field d Ω) (ω : Ω) :
    realPath (ξ.driftPart H) ω =
      cumulative Prod.fst (base d) (fun y => ξ.drift (H (y,ω))) := by
  funext t
  rw [realPath,driftPart,cumulative,← timeInterval_toNNReal t,
    ← integral_indicator (measurable_fst measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [upTo,indicator,mem_preimage,mem_Ioc,mem_ofPred_eq]
  split <;> simp [drift,χ]

theorem largePart_cumulative (ξ : Noise d P) (H : Field d Ω) (ω : Ω) :
    realPath (ξ.largePart H) ω = cumulative markTime (ξ.N ω) (retain (jump H) 0 ω) := by
  funext t
  rw [realPath,largePart_eq,rawPath,timeInterval_toNNReal]
  rfl

theorem jumpSquare_cumulative (ξ : Noise d P) (H : Field d Ω) (ω : Ω) :
    realPath (ξ.jumpSquare H) ω =
      cumulative markTime (ξ.N ω) (fun a => jump H ω a ^ 2) := by
  funext t
  rw [realPath,jumpSquare_eq,rawPath,timeInterval_toNNReal]
  rfl

def cutoffPath (ξ : Noise d P) (H : Field d Ω) (j : ℕ) (t : ℝ≥0) :=
  ξ.approx (upTo t H) j

def cutoffSquare (ξ : Noise d P) (H : Field d Ω) (j : ℕ) (ω : Ω) :=
  cumulative markTime (ξ.N ω) (fun a => retain (jump H) j ω a ^ 2)

theorem cutoffPath_eq (ξ : Noise d P) (H : Field d Ω) (j : ℕ) (ω : Ω) :
    realPath (ξ.cutoffPath H j) ω =
      (realPath (ξ.driftPart H) ω -
        cumulative markTime ξ.intensity (fun a => χ (retain (jump H) j ω a))) +
        cumulative markTime (ξ.N ω) (retain (jump H) j ω) := by
  funext t
  simp only [cutoffPath,realPath,approx,driftPart,Pi.sub_apply,Pi.add_apply]
  change _ + (∫ a, above j (jump (upTo t.toNNReal H) ω a) ∂ξ.N ω) -
    (∫ a, χ (above j (jump (upTo t.toNNReal H) ω a)) ∂ξ.intensity) = _
  rw [transform_upTo H _ (above j) (by simp [above]),
    transform_upTo H _ (fun x => χ (above j x)) (by simp [χ,above]),
    integral_indicator (measurable_markTime measurableSet_Ioc),
    integral_indicator (measurable_markTime measurableSet_Ioc),timeInterval_toNNReal]
  simp only [cumulative,retain]
  ring

theorem cutoffSquare_measurable (hp : ξ.Predictable H) (ha : ξ.admissible H)
    (j : ℕ) (t : ℝ) : AEMeasurable (fun ω => ξ.cutoffSquare H j ω t) P := by
  let R : MarkField d Ω := fun ω a => retain (jump H) j ω a ^ 2
  have hr : ξ.RealPredictable R := (hp.jump.truncate j).realtest (f := fun x => x ^ 2) (by fun_prop)
  have hi : ∀ᵐ ω ∂P, Integrable (R ω) (ξ.N ω) :=
    (hp.jump_square ha).mono fun ω hω => retained_square (hp.jump.path ω) hω j
  have hu := (hr.markUpTo t.toNNReal).sample_meas (hi.mono fun _ h =>
    h.indicator (measurable_markTime measurableSet_Ioc))
  simpa only [markUpTo,integral_indicator (measurable_markTime measurableSet_Ioc),
    timeInterval_toNNReal,R,cutoffSquare,cumulative] using hu

theorem cutoffSquare_uniform (hp : ξ.Predictable H) (ha : ξ.admissible H) (T : ℝ) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun j => ξ.cutoffSquare H j ω)
      (realPath (ξ.jumpSquare H) ω) atTop (Icc 0 T) := by
  filter_upwards [hp.jump_square ha] with ω hi
  rw [jumpSquare_cumulative]
  refine primitive_uniform (S := fun t => markTime ⁻¹' Ioc 0 t)
    (fun _ ht => preimage_mono (Ioc_subset_Ioc le_rfl ht.2)) hi.integrableOn
    (fun j => (retained_square (hp.jump.path ω) hi j).integrableOn.aestronglyMeasurable) ?_ ?_
  · intro j a
    simp only [retain,above]
    split <;> simp [sq_nonneg]
  · intro a
    exact tendsto_const_nhds.congr' ((eventually_above (jump H ω a)).mono fun _ h =>
      (congrArg (· ^ 2) h).symm)

theorem cutoff_prefix (hp : ξ.Predictable H) (ha : ξ.admissible H)
    (j : ℕ) (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ (Z A : ℝ → ℝ) (k : ℕ → ℕ), StrictMono k → ContinuousOn Z (Icc 0 T) →
      Tendsto (prefixError T Z A ∘ k) atTop (𝓝 0) →
      Tendsto (prefixError T (Z + realPath (ξ.cutoffPath H j) ω)
        (A + ξ.cutoffSquare H j ω) ∘ k) atTop (𝓝 0) := by
  filter_upwards [hp.finite ha,hp.jump_square ha,ξ.ae_simpleSample] with ω hi hsq hs
  intro Z A k hk hc hz
  let D := realPath (ξ.driftPart H) ω
  let V := cumulative markTime ξ.intensity (fun a => χ (retain (jump H) j ω a))
  let U := cumulative markTime (ξ.N ω) (retain (jump H) j ω)
  have hd : GridBV T D := by
    rw [show D = _ from ξ.driftPart_eq H ω]
    exact cumulative_gridBV measurable_fst hi.1 hT
  have hv : GridBV T V := cumulative_gridBV measurable_markTime (hi.2 j).2 hT
  have hu : GridBV T U := cumulative_gridBV measurable_markTime (hi.2 j).1 hT
  have cd : Continuous D := by
    rw [show D = _ from ξ.driftPart_eq H ω]
    exact cumulative_continuous measurable_fst hi.1 (base_time_null d)
  have cv : Continuous V := cumulative_continuous measurable_markTime (hi.2 j).2 ξ.intensity_time_null
  have h0 := (hd.sub hv).prefix_zero hT (cd.sub cv).continuousOn hk
  have h1 := prefixError_add hT hk hc (hd.sub hv) hz h0
  rw [add_zero] at h1
  have h2 : Tendsto (prefixError T U (ξ.cutoffSquare H j ω) ∘ k) atTop (𝓝 0) :=
    (prefixError_atomic hs ((hp.jump.truncate j).path ω) (hi.2 j).1
      (retained_square (hp.jump.path ω) hsq j) hT).comp hk.tendsto_atTop
  rw [cutoffPath_eq,← add_assoc]
  exact prefixError_add hT hk (hc.add (cd.sub cv).continuousOn) hu h1 h2

end LevyIntegration.Noise
