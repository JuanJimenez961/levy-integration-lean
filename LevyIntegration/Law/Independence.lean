module

public import LevyIntegration.Law.Exponent
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-!
# Independent scattering

For deterministic integrands with disjoint supports each point contributes to
at most one exponent. Factoring the joint characteristic function therefore
gives independence. This applies in particular to the values of the basis on
arbitrary disjoint families of deterministic sets of finite measure.
-/

open ProbabilityTheory MeasureTheory Filter Set Complex WithLp
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {f : ι → ST d → ℝ} {Y : ι → Ω → ℝ}

private theorem map_disjoint_sum [Fintype ι] {A : Type*} [AddCommMonoid A]
    (g : ℝ → A) (hg : g 0 = 0)
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) (x : ST d) :
    g (∑ i, f i x) = ∑ i, g (f i x) := by
  by_cases h : ∃ i, f i x ≠ 0
  · obtain ⟨i,hi⟩ := h
    have he (j : ι) (_ : j ∈ Finset.univ) (hji : j ≠ i) : f j x = 0 :=
      (hd j i hji x).resolve_right hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) he,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j hj hji => by rw [he j hj hji,hg])]
  · push Not at h
    simp [h,hg]

theorem IsIntegral.phase_sum_of_disjoint [Fintype ι]
    (h : ∀ i, ξ.IsIntegral (deterministic (f i)) (Y i))
    (hm : ∀ i, Measurable (f i))
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) (u : ℝ) :
    (∫ ω, phase u (∑ i, Y i ω) ∂P) = ∏ i, ∫ ω, phase u (Y i ω) ∂P := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  have hp := fun i => ξ.deterministic_predictable (hm i)
  have hsum : ξ.IsIntegral (deterministic (fun s => ∑ i, f i s)) (fun ω => ∑ i, Y i ω) := by
    have he : deterministic (Ω := Ω) (fun s => ∑ i, f i s) =
        ∑ i, deterministic (f i) := by funext z; simp [deterministic,Finset.sum_apply]
    rw [he]
    simpa only [← Finset.sum_apply] using ξ.integral_finset_sum Finset.univ hp h
  have ha (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun s => ξ.drift (f i s)) (base d) := by
    obtain ⟨ω,hω⟩ := ((hp i).finite (h i).1).exists
    exact hω.1
  have hb (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun z => jumpTerm u (f i z.1 * z.2)) ξ.intensity := by
    have hg : Measurable (fun z : ST d × ℝ => f i z.1 * z.2) :=
      ((hm i).comp measurable_fst).mul measurable_snd
    apply jumpTerm_integrable hg
    obtain ⟨ω,hω⟩ := (h i).1.exists
    rw [intensity, lintegral_prod _ ((measurable_const.min hg.eNorm).pow_const _).aemeasurable]
    exact ne_top_of_le_ne_top hω <| lintegral_mono fun _ => le_add_self
  have he (s : ST d) := map_disjoint_sum ξ.drift (by simp [drift,χ]) hd s
  have hj (z : ST d × ℝ) := map_disjoint_sum (fun x => jumpTerm u (x * z.2)) (by simp) hd z.1
  rw [hsum.phase_deterministic (by fun_prop)]
  simp_rw [he,hj,fun i => (h i).phase_deterministic (hm i)]
  rw [integral_finsetSum _ ha,integral_finsetSum _ hb]
  simp only [Finset.sum_mul,ofReal_sum,← Finset.sum_add_distrib,Complex.exp_sum]

private theorem independent_finite [Fintype ι]
    (h : ∀ i, ξ.IsIntegral (deterministic (f i)) (Y i))
    (hm : ∀ i, Measurable (f i))
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) :
    iIndepFun Y P := by
  let _ := ξ.isProbability
  have hp := fun i => ξ.deterministic_predictable (hm i)
  have hY := fun i => (h i).aemeasurable (hp i)
  apply (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) hY).mpr
  intro t
  have ht (i : ι) : ξ.IsIntegral (deterministic (t i • f i)) (t i • Y i) :=
    (h i).smul (hp i) (t i)
  have hd' (i j : ι) (hij : i ≠ j) (s : ST d) :
      (t i • f i) s = 0 ∨ (t j • f j) s = 0 := by
    rcases hd i j hij s with hi|hj
    · simp [hi]
    · simp [hj]
  have hh := IsIntegral.phase_sum_of_disjoint ht (fun i => measurable_const.mul (hm i)) hd' 1
  have hme : AEMeasurable (fun ω => toLp 2 (Y · ω)) P := by fun_prop
  rw [charFun_apply, integral_map hme (by fun_prop)]
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    simp [phase,PiLp.inner_apply,mul_comm]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply,integral_map (hY i) (by fun_prop)]
    simp [phase,mul_comm]

/-- Independence for any family of deterministic integrands with disjoint supports. -/
theorem IsIntegral.iIndepFun
    (h : ∀ i, ξ.IsIntegral (deterministic (f i)) (Y i))
    (hm : ∀ i, Measurable (f i))
    (hd : ∀ i j, i ≠ j → ∀ y, f i y = 0 ∨ f j y = 0) :
    iIndepFun Y P := by
  rw [iIndepFun_iff_finset]
  exact fun s => independent_finite (f := fun i : s => f i) (fun i => h i) (fun i => hm i)
    (fun i j hij => hd _ _ (fun e => hij (Subtype.ext e)))

/-- Values on pairwise disjoint deterministic sets of finite measure are independent. -/
theorem BasisValue.iIndepFun {D : ι → Set (ST d)}
    (h : ∀ i, ξ.BasisValue (Prod.fst ⁻¹' D i) (Y i))
    (hm : ∀ i, MeasurableSet (D i)) (hf : ∀ i, base d (D i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint D)) :
    iIndepFun Y P := by
  refine IsIntegral.iIndepFun (f := fun i => (D i).indicator (fun _ => 1))
    (ξ := ξ) ?_ (fun i => measurable_const.indicator (hm i)) ?_
  · intro i
    exact (basis_deterministic_iff (hm i) (hf i)).mp (h i)
  · intro i j hij y
    by_cases hi : y ∈ D i
    · exact Or.inr (indicator_of_notMem (disjoint_left.mp (hd hij) hi) _)
    · exact Or.inl (indicator_of_notMem hi _)

end LevyIntegration.Noise
