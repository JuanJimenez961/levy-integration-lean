module

public import LevyIntegration.Gaussian.Locality
public import LevyIntegration.Law.Independence
import all LevyIntegration.Law.Independence

@[expose] public section

/-! # Independent scattering of the Gaussian white noise

Linearity of the isometry gives the Gaussian law of each deterministic
linear combination. For disjoint supports the cross terms vanish, so
the characteristic function factors on every finite subfamily.
-/

open MeasureTheory ProbabilityTheory Filter Set Complex WithLp
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H : Field d Ω} {X : Ω → ℝ}
    {f : ι → ST d → ℝ} {Y : ι → Ω → ℝ}

theorem Integral.smul (h : W.Integral H X) (c : ℝ) :
    W.Integral (c • H) (c • X) := by
  obtain ⟨hp,g,hg,hx⟩ := h
  refine ⟨hp.smul c,c • g,(hg.const_smul c).trans (Lp.coeFn_smul c g.val).symm,?_⟩
  rw [map_smul]
  exact (hx.const_smul c).trans (Lp.coeFn_smul c _).symm

theorem Integral.sum_deterministic [Fintype ι]
    (h : ∀ i, W.Integral (deterministic (f i)) (Y i)) (hm : ∀ i, Measurable (f i)) :
    W.Integral (deterministic (fun s => ∑ i, f i s)) (fun ω => ∑ i, Y i ω) := by
  choose g hg hy using fun i => (h i).2
  refine ⟨ξ.deterministic_predictable (by fun_prop),∑ i, g i,?_,?_⟩
  · have he : (∑ i, g i).val = ∑ i, (g i).val := map_sum ξ.predictableL2.subtype g _
    rw [he]
    apply EventuallyEq.trans _ (Lp.coeFn_fun_finsetSum _ _).symm
    filter_upwards [ae_all_iff.mpr hg] with z hz
    exact Finset.sum_congr rfl fun i _ => hz i
  · rw [map_sum]
    apply EventuallyEq.trans _ (Lp.coeFn_fun_finsetSum _ _).symm
    filter_upwards [ae_all_iff.mpr hy] with ω hω
    exact Finset.sum_congr rfl fun i _ => hω i

theorem Integral.set_law {D : Set (ST d)}
    (hi : W.Integral (deterministic (D.indicator 1)) X)
    (hm : MeasurableSet D) : P.map X = gaussianReal 0 (base d D).toNNReal := by
  rw [hi.gaussian (measurable_const.indicator hm)]
  have he (z) : (D.indicator (1 : ST d → ℝ) z) ^ 2 = D.indicator (fun _ => (1:ℝ)) z := by
    by_cases h : z ∈ D <;> simp [h]
  simp_rw [he]
  rw [integral_indicator_const _ hm,measureReal_def,smul_eq_mul,mul_one]
  simp

theorem Integral.phase_deterministic {φ : ST d → ℝ}
    (hi : W.Integral (deterministic φ) X) (hm : Measurable φ) :
    (∫ ω, phase 1 (X ω) ∂P) = Complex.exp (-(↑(∫ z, φ z ^ 2 ∂base d) : ℂ) / 2) := by
  have hx := hi.memLp.aestronglyMeasurable.aemeasurable
  have he : (∫ ω, phase 1 (X ω) ∂P) = charFun (P.map X) 1 := by
    rw [charFun_apply,integral_map hx (by fun_prop)]
    simp [phase]
  have hn : 0 ≤ ∫ z, φ z ^ 2 ∂base d := integral_nonneg fun _ => sq_nonneg _
  rw [he,hi.gaussian hm,charFun_gaussianReal]
  simp [Real.coe_toNNReal _ hn,neg_div]

theorem Integral.phase_sum_of_disjoint [Fintype ι]
    (h : ∀ i, W.Integral (deterministic (f i)) (Y i))
    (hm : ∀ i, Measurable (f i))
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) :
    (∫ ω, phase 1 (∑ i, Y i ω) ∂P) = ∏ i, ∫ ω, phase 1 (Y i ω) ∂P := by
  let _ := ξ.isProbability
  have hsq (i) (_ : i ∈ Finset.univ) : Integrable (fun y => f i y ^ 2) (base d) := by
    have hi := (fieldEnergy_ne_top_iff (h i).1.measurable).mp (h i).energy
    obtain ⟨ω,hω⟩ := hi.integrable_sq.prod_left_ae.exists
    exact hω
  have he := map_disjoint_sum (fun x => x ^ 2) (by simp) hd
  rw [(Integral.sum_deterministic h hm).phase_deterministic (by fun_prop)]
  simp_rw [he,fun i => (h i).phase_deterministic (hm i)]
  rw [integral_finsetSum _ hsq]
  simp only [ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_div,Complex.exp_sum]

private theorem independent_finite [Fintype ι]
    (h : ∀ i, W.Integral (deterministic (f i)) (Y i))
    (hm : ∀ i, Measurable (f i))
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) :
    ProbabilityTheory.iIndepFun Y P := by
  let _ := ξ.isProbability
  have hY := fun i => (h i).memLp.aestronglyMeasurable.aemeasurable
  apply (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) hY).mpr
  intro t
  have ht (i : ι) : W.Integral (deterministic (t i • f i)) (t i • Y i) :=
    (h i).smul (t i)
  have hd' (i j : ι) (hij : i ≠ j) (s : ST d) :
      (t i • f i) s = 0 ∨ (t j • f j) s = 0 := by
    rcases hd i j hij s with hi|hj
    · simp [hi]
    · simp [hj]
  have hh := Integral.phase_sum_of_disjoint ht (fun i => measurable_const.mul (hm i)) hd'
  have hme : AEMeasurable (fun ω => toLp 2 (Y · ω)) P := by fun_prop
  rw [charFun_apply, integral_map hme (by fun_prop)]
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    simp [phase,PiLp.inner_apply,mul_comm]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply,integral_map (hY i) (by fun_prop)]
    simp [phase,mul_comm]

theorem Integral.iIndepFun
    (h : ∀ i, W.Integral (deterministic (f i)) (Y i))
    (hm : ∀ i, Measurable (f i))
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) :
    ProbabilityTheory.iIndepFun Y P := by
  rw [iIndepFun_iff_finset]
  exact fun s => independent_finite (f := fun i : s => f i) (fun i => h i) (fun i => hm i)
    (fun i j hij => hd _ _ (fun e => hij (Subtype.ext e)))

theorem Integral.set_iIndepFun {D : ι → Set (ST d)}
    (h : ∀ i, W.Integral (deterministic ((D i).indicator 1)) (Y i))
    (hm : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Function.onFun Disjoint D)) :
    ProbabilityTheory.iIndepFun Y P := by
  refine Integral.iIndepFun h (fun i => measurable_const.indicator (hm i)) ?_
  intro i j hij y
  by_cases hi : y ∈ D i
  · exact Or.inr (indicator_of_notMem (disjoint_left.mp (hd hij) hi) _)
  · exact Or.inl (indicator_of_notMem hi _)

end LevyIntegration.Noise.GaussianWhite
