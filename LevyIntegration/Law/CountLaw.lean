module

public import LevyIntegration.LargeMarks
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# Characteristic function of linear combinations of Poisson counts

The Poisson law on finite disjoint sets gives a product measure on count
vectors. Each marginal is evaluated with the Poisson characteristic
function from Mathlib.
-/

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal NNReal Topology
noncomputable section

namespace LevyIntegration

/-- Fourier character on the real line, in the convention of charFun. -/
def phase (u x : ℝ) : ℂ := exp (↑(x * u) * I)

@[simp] theorem phase_zero (u : ℝ) : phase u 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (u x : ℝ) : ‖phase u x‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem phase_continuous (u : ℝ) : Continuous (phase u) := by unfold phase; fun_prop

theorem phase_add (u x y : ℝ) : phase u (x+y) = phase u x * phase u y := by
  simp only [phase, add_mul, ofReal_add, exp_add]

theorem phase_sub (u x y : ℝ) : phase u (x-y) =
    phase u x * exp (-(↑(y*u) * I)) := by
  unfold phase
  rw [sub_mul, ofReal_sub, sub_mul, sub_eq_add_neg, exp_add]

theorem phase_sum {ι : Type*} [Fintype ι] (u : ℝ) (f : ι → ℝ) :
    phase u (∑ i, f i) = ∏ i, phase u (f i) := by
  simp only [phase, Finset.sum_mul, ofReal_sum, Complex.exp_sum]

theorem phase_poisson (r : ℝ≥0) (u c : ℝ) :
    (∫ k : ℕ, phase u ((k:ℝ) * c) ∂poissonMeasure r) =
    exp ((r:ℝ) • (phase u c - 1)) := by
  have h := charFun_map_cast_poissonMeasure r (c*u)
  rw [charFun_apply, integral_map .of_discrete (by fun_prop)] at h
  simpa only [Real.inner_apply, phase, mul_assoc, real_smul] using h

namespace Noise
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] {B : ι → Set (ST d × ℝ)}
    (ξ : Noise d P)

def counts (B : ι → Set (ST d × ℝ)) (ω : Ω) (i : ι) : ℕ :=
  ⌊(ξ.N ω (B i)).toReal⌋₊

omit [Fintype ι] in
theorem counts_measurable (hm : ∀ i, MeasurableSet (B i)) : Measurable (ξ.counts B) := by
  exact Measurable.of_eval fun i =>
    (((Measure.measurable_coe (hm i)).comp ξ.measurable).ennreal_toReal).nat_floor

theorem counts_law (hm : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (hp : ∀ i, ∀ z ∈ B i, 0 < z.1.1) (hf : ∀ i, ξ.intensity (B i) ≠ ∞) :
    P.map (ξ.counts B) = Measure.pi (fun i => poissonMeasure (ξ.intensity (B i)).toNNReal) := by
  classical
  let _ := ξ.isProbability
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (ξ.counts_measurable hm) (measurableSet_singleton k), Measure.pi_singleton]
  let e := (Fintype.equivFin ι).symm
  have h := ξ.future 0 univ MeasurableSet.univ _ (B ∘ e)
    (fun j => hm (e j)) (fun _ _ h => hd (e.injective.ne h))
    (fun j => hp (e j)) (fun j => hf (e j)) (k ∘ e)
  rw [measure_univ, one_mul, univ_inter] at h
  rw [← e.prod_comp (fun i => poissonMeasure (ξ.intensity (B i)).toNNReal {k i})]
  refine Eq.trans ?_ h
  apply measure_congr
  have hn := ae_all_iff.mpr fun i => ξ.ae_nat_count (hm i) (hp i) (hf i)
  filter_upwards [hn] with ω hω
  simp only [mem_preimage, mem_singleton_iff, funext_iff, Function.comp_apply]
  rw [e.surjective.forall]
  apply forall_congr'
  intro j
  obtain ⟨n,hn⟩ := hω (e j)
  simp [counts, hn]

theorem phase_counts (hm : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (hp : ∀ i, ∀ z ∈ B i, 0 < z.1.1) (hf : ∀ i, ξ.intensity (B i) ≠ ∞)
    (u : ℝ) (c : ι → ℝ) :
    (∫ ω, phase u (∑ i, (ξ.N ω).real (B i) • c i) ∂P) =
    exp (∑ i, ξ.intensity.real (B i) • (phase u (c i) - 1)) := by
  classical
  let f := fun i (k : ℕ) => phase u ((k:ℝ) * c i)
  have he : (∫ ω, phase u (∑ i, (ξ.N ω).real (B i) • c i) ∂P) =
      ∫ x : ι → ℕ, ∏ i, f i (x i) ∂P.map (ξ.counts B) := by
    rw [integral_map (ξ.counts_measurable hm).aemeasurable
      (Measurable.aestronglyMeasurable (Measurable.of_discrete))]
    apply integral_congr_ae
    have hn := ae_all_iff.mpr fun i => ξ.ae_nat_count (hm i) (hp i) (hf i)
    filter_upwards [hn] with ω hω
    rw [phase_sum]
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨n,hn⟩ := hω i
    simp [counts, f, measureReal_def, hn]
  rw [he, ξ.counts_law hm hd hp hf, integral_fintype_prod_eq_prod f, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact
    phase_poisson (ξ.intensity (B i)).toNNReal u (c i)

end Noise
end LevyIntegration
