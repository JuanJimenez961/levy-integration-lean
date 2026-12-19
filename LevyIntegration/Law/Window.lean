module

public import LevyIntegration.Law.CountLaw
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The Poisson exponential formula on a finite-intensity window

The integrand is deterministic. No moment of its large values under the
intensity is needed, only pathwise integrability against the counts.
-/

open MeasureTheory Filter Set Complex
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Set (ST d × ℝ)}

private theorem finite_window_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} (hD : MeasurableSet D) (hf : μ D ≠ ∞) (f : SimpleFunc X ℝ) :
    (∫ z in D, f z ∂μ) =
      ∑ r : f.range, μ.real ((f ⁻¹' {r.val}) ∩ D) • r.val := by
  let _ : IsFiniteMeasure (μ.restrict D) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  rw [f.integral_eq_sum f.integrable_of_isFiniteMeasure, ← Finset.sum_attach]
  simp only [measureReal_def, Measure.restrict_apply' hD, Finset.univ_eq_attach]

private theorem finite_window_phase {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : Set X} (hD : MeasurableSet D) (hf : μ D ≠ ∞) (f : SimpleFunc X ℝ) (u : ℝ) :
    (∫ z in D, phase u (f z) - 1 ∂μ) =
      ∑ r : f.range, μ.real ((f ⁻¹' {r.val}) ∩ D) • (phase u r.val - 1) := by
  let _ : IsFiniteMeasure (μ.restrict D) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  let g := fun x => phase u x - 1
  change (∫ z in D, (f.map g) z ∂μ) = _
  rw [← SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _),
    f.map_integral g f.integrable_of_isFiniteMeasure (by simp [g]), ← Finset.sum_attach]
  simp only [g, measureReal_def, Measure.restrict_apply' hD, Finset.univ_eq_attach]

theorem phase_limit [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (X n) P)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (u : ℝ) :
    Tendsto (fun n => ∫ ω, phase u (X n ω) ∂P) atTop
      (𝓝 (∫ ω, phase u (Y ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => ((phase_continuous u).measurable.comp_aemeasurable (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => (norm_phase _ _).le) ?_
  filter_upwards [ht] with ω hω
  exact ((phase_continuous u).tendsto _).comp hω

namespace Noise
variable (ξ : Noise d P)

theorem phase_simple_window (hm : MeasurableSet W) (hp : ∀ z ∈ W, 0 < z.1.1)
    (hf : ξ.intensity W ≠ ∞) (f : SimpleFunc (ST d × ℝ) ℝ) (u : ℝ) :
    (∫ ω, phase u (∫ z in W, f z ∂ξ.N ω) ∂P) =
      exp (∫ z in W, phase u (f z) - 1 ∂ξ.intensity) := by
  classical
  let B := fun r : f.range => (f ⁻¹' {r.val}) ∩ W
  have hB (r) : MeasurableSet (B r) := (f.measurableSet_preimage _).inter hm
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j h
    exact disjoint_left.mpr fun z hi hj => h (Subtype.ext
      ((show f z = i.val from hi.1).symm.trans hj.1))
  rw [finite_window_phase hm hf, ← ξ.phase_counts hB hd
    (fun _ z hz => hp z hz.2) (fun _ => ne_top_of_le_ne_top hf (measure_mono inter_subset_right))
    u (fun r => r.val)]
  apply integral_congr_ae
  filter_upwards [ξ.ae_nat_count hm hp hf] with ω hω
  obtain ⟨k,hk⟩ := hω
  rw [finite_window_sum hm (hk.trans_ne (ENNReal.natCast_ne_top k))]

theorem simple_window_measurable (hm : MeasurableSet W) (hp : ∀ z ∈ W, 0 < z.1.1)
    (hf : ξ.intensity W ≠ ∞) (f : SimpleFunc (ST d × ℝ) ℝ) :
    AEMeasurable (fun ω => ∫ z in W, f z ∂ξ.N ω) P := by
  let B := fun r : f.range => (f ⁻¹' {r.val}) ∩ W
  have hB (r) : MeasurableSet (B r) := (f.measurableSet_preimage _).inter hm
  have h : Measurable (fun ω => ∑ r : f.range, (ξ.N ω).real (B r) • r.val) :=
    Finset.measurable_fun_sum _ fun r _ =>
      (((Measure.measurable_coe (hB r)).comp ξ.measurable).ennreal_toReal).smul measurable_const
  refine h.aemeasurable.congr ?_
  filter_upwards [ξ.ae_nat_count hm hp hf] with ω hω
  obtain ⟨k,hk⟩ := hω
  exact (finite_window_sum hm (hk.trans_ne (ENNReal.natCast_ne_top k)) f).symm

theorem phase_window (hm : MeasurableSet W) (hp : ∀ z ∈ W, 0 < z.1.1)
    (hf : ξ.intensity W ≠ ∞) {f : ST d × ℝ → ℝ} (h : Measurable f)
    (hi : ∀ᵐ ω ∂P, IntegrableOn f W (ξ.N ω)) (u : ℝ) :
    (∫ ω, phase u (∫ z in W, f z ∂ξ.N ω) ∂P) =
      exp (∫ z in W, phase u (f z) - 1 ∂ξ.intensity) := by
  let _ := ξ.isProbability
  let _ : IsFiniteMeasure (ξ.intensity.restrict W) := ⟨by
    rwa [Measure.restrict_apply_univ,lt_top_iff_ne_top]⟩
  let g := SimpleFunc.approxOn f h univ 0 (mem_univ _)
  let Y (n : ℕ) (ω : Ω) := ∫ z in W, g n z ∂ξ.N ω
  have hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (∫ z in W, f z ∂ξ.N ω)) := by
    filter_upwards [hi, ξ.ae_nat_count hm hp hf] with ω hω hc
    obtain ⟨k,hk⟩ := hc
    let _ : IsFiniteMeasure ((ξ.N ω).restrict W) := ⟨by
      rw [Measure.restrict_apply_univ,hk]; exact ENNReal.natCast_lt_top k⟩
    have ht := tendsto_integral_approxOn_of_measurable (s := univ) hω h
      (ae_of_all _ fun x => subset_closure (mem_univ _)) (mem_univ 0) (integrable_zero _ _ _)
    simpa only [g,Y,SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _)]
      using ht
  have h₁ := phase_limit (X := Y) (fun n => ξ.simple_window_measurable hm hp hf (g n)) hy u
  have h₂ : Tendsto (fun n => ∫ z in W, phase u (g n z) - 1 ∂ξ.intensity) atTop
      (𝓝 (∫ z in W, phase u (f z) - 1 ∂ξ.intensity)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
      (fun n => (((phase_continuous u).measurable.comp (g n).measurable).sub
        measurable_const).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · apply (norm_sub_le _ _).trans
      norm_num
    · have hg : Tendsto (fun n => g n z) atTop (𝓝 (f z)) :=
        SimpleFunc.tendsto_approxOn h (mem_univ _) (x := z) (by simp)
      exact (((phase_continuous u).tendsto _).comp hg).sub tendsto_const_nhds
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n =>
    ξ.phase_simple_window hm hp hf (g n) u)) ((Complex.continuous_exp.tendsto _).comp h₂)

end Noise
end LevyIntegration
