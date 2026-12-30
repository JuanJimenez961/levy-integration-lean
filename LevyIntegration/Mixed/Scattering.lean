module

public import LevyIntegration.Mixed.Law

@[expose] public section

/-! # Independent scattering for deterministic integrands -/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.MixedBasis

open GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {B : ξ.MixedBasis} {H G : Field d Ω} {I J : Ω → ℝ}

open ProbabilityTheory WithLp
variable {f g : ST d → ℝ} {X Y : Ω → ℝ}

private theorem phase_product (B : ξ.MixedBasis) (hf : Measurable f) (hg : Measurable g)
    (hx : ξ.IsIntegral (deterministic f) X) (hy : B.white.Integral (deterministic g) Y) :
    (∫ ω, phase 1 (X ω + Y ω) ∂P) =
      (∫ ω, phase 1 (X ω) ∂P) * (∫ ω, phase 1 (Y ω) ∂P) := by
  let _ := ξ.isProbability
  have hi := B.independent_deterministic hf hg hx hy.localIntegral
  have hX := hx.aemeasurable (ξ.deterministic_predictable hf)
  have hY := hy.memLp.aestronglyMeasurable.aemeasurable
  have he {V : Ω → ℝ} (hv : AEMeasurable V P) :
      (∫ ω, phase 1 (V ω) ∂P) = MeasureTheory.charFun (P.map V) 1 := by
    rw [charFun_apply,integral_map hv (by fun_prop)]
    simp [phase]
  rw [he (V := fun ω => X ω + Y ω) (hX.add hY),he hX,he hY,hi.charFun_map_fun_add_eq_mul hX hY]
  rfl

variable {ι : Type*} {F : ι → ST d → ℝ} {U : ι → Ω → ℝ}

theorem IsIntegral.phase_sum_of_disjoint [Fintype ι]
    (h : ∀ i, B.IsIntegral (deterministic (F i)) (U i))
    (hm : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0) :
    (∫ ω, phase 1 (∑ i, U i ω) ∂P) = ∏ i, ∫ ω, phase 1 (U i ω) ∂P := by
  choose J Z hj hz _ he using fun i => deterministic_components (h i) (hm i)
  have hp := fun i => ξ.deterministic_predictable (hm i)
  have hJ : ξ.IsIntegral (deterministic (fun y => ∑ i, F i y)) (fun ω => ∑ i, J i ω) := by
    have he' : deterministic (Ω := Ω) (fun y => ∑ i, F i y) =
        ∑ i, deterministic (F i) := by funext z; simp [deterministic,Finset.sum_apply]
    rw [he']
    simpa only [← Finset.sum_apply] using ξ.integral_finset_sum Finset.univ hp hj
  have mg (i) : Measurable (B.σ • F i) := measurable_const.mul (hm i)
  have hZ := Integral.sum_deterministic hz mg
  have hd' (i j : ι) (hij : i ≠ j) (s : ST d) :
      (B.σ • F i) s = 0 ∨ (B.σ • F j) s = 0 := by
    rcases hd i j hij s with hi|hj
    · simp [hi]
    · simp [hj]
  simp_rw [he,Pi.add_apply,Finset.sum_add_distrib]
  rw [B.phase_product (by fun_prop) (by fun_prop) hJ hZ,
    Noise.IsIntegral.phase_sum_of_disjoint hj hm hd 1,
    Integral.phase_sum_of_disjoint hz mg hd',← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (B.phase_product (hm i) (mg i) (hj i) (hz i)).symm

private theorem independent_finite [Fintype ι]
    (h : ∀ i, B.IsIntegral (deterministic (F i)) (U i))
    (hm : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0) :
    iIndepFun U P := by
  let _ := ξ.isProbability
  have hU := fun i => (h i).aemeasurable
  apply (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) hU).mpr
  intro t
  have ht (i : ι) : B.IsIntegral (deterministic (t i • F i)) (t i • U i) :=
    (h i).smul (t i)
  have hd' (i j : ι) (hij : i ≠ j) (s : ST d) :
      (t i • F i) s = 0 ∨ (t j • F j) s = 0 := by
    rcases hd i j hij s with hi|hj
    · simp [hi]
    · simp [hj]
  have hh := IsIntegral.phase_sum_of_disjoint ht (fun i => measurable_const.mul (hm i)) hd'
  have hme : AEMeasurable (fun ω => toLp 2 (U · ω)) P := by fun_prop
  rw [charFun_apply, integral_map hme (by fun_prop)]
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    simp [phase,PiLp.inner_apply,mul_comm]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply,integral_map (hU i) (by fun_prop)]
    simp [phase,mul_comm]

theorem IsIntegral.iIndepFun
    (h : ∀ i, B.IsIntegral (deterministic (F i)) (U i))
    (hm : ∀ i, Measurable (F i))
    (hd : ∀ i j, i ≠ j → ∀ y, F i y = 0 ∨ F j y = 0) :
    ProbabilityTheory.iIndepFun U P := by
  rw [iIndepFun_iff_finset]
  exact fun s => independent_finite (F := fun i : s => F i) (fun i => h i) (fun i => hm i)
    (fun i j hij => hd i j (fun e => hij (Subtype.ext e)))

end LevyIntegration.Noise.MixedBasis
