module

public import LevyIntegration.RealMark
public import LevyIntegration.Linear

@[expose] public section

/-!
# Linearity by stopping the two characteristics

The second-moment argument first gives convergence of the error for
integrands whose characteristics have finite expectation. We stop each
integrand separately. Whenever the sum of the two total characteristics
is below the stopping level, every approximant agrees with its stopped
version. These events exhaust the sample space up to a null set.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LevyIntegration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Subtraction preserves convergence in probability. -/
theorem tendstoInMeasure_sub_real {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hg : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun j ω => f j ω - g j ω) atTop (F - G) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε/2) (half_pos hε)).add (hg (ε/2) (half_pos hε))
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun j => le_trans (measure_mono ?_) (measure_union_le _ _))
  intro ω hω
  simp only [Pi.sub_apply, mem_ofPred_eq, mem_union] at hω ⊢
  rw [sub_sub_sub_comm] at hω
  by_contra! hn
  exact (not_lt_of_ge (hω.trans (norm_sub_le _ _))) (by linarith [hn.1, hn.2])

/-- To prove convergence in probability one may restrict the approximants
to any increasing sequence of events of the form M < n with M finite a.s. -/
theorem tendstoInMeasure_of_finite_mass [IsFiniteMeasure P]
    {M : Ω → ℝ≥0∞} (hm : Measurable M) (hfin : ∀ᵐ ω ∂P, M ω ≠ ∞)
    {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hloc : ∀ n : ℕ, ∃ g : ℕ → Ω → ℝ, TendstoInMeasure P g atTop F ∧
      ∀ j ω, M ω < n → f j ω = g j ω) : TendstoInMeasure P f atTop F := by
  let A := fun n : ℕ => {ω | (n : ℝ≥0∞) ≤ M ω}
  have hA : ∀ n, MeasurableSet (A n) := fun _ => measurableSet_le measurable_const hm
  have hanti : Antitone A := fun i j hij ω hω =>
    (show (i : ℝ≥0∞) ≤ j by exact_mod_cast hij).trans hω
  have hzero : P (⋂ n, A n) = 0 := by
    rw [ae_iff] at hfin
    refine measure_mono_null ?_ hfin
    intro ω hω h
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
    exact hn.not_ge (mem_iInter.mp hω n)
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  refine fun ε hε => tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge zero_le h).elim, ?_⟩
  intro δ hδ
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hδ).exists
  obtain ⟨g,hg,he⟩ := hloc n
  have h := (hg ε hε).const_add (P (A n))
  rw [add_zero] at h
  filter_upwards [h.eventually_lt_const hn] with j hj
  refine lt_of_le_of_lt (le_trans (measure_mono ?_) (measure_union_le _ _)) hj
  intro ω hω
  by_cases hmω : M ω < n
  · exact Or.inr (by simpa only [mem_ofPred_eq, he j ω hmω] using hω)
  · exact Or.inl (le_of_not_gt hmω)

namespace Noise

variable {ξ : Noise d P} {H G : Field d Ω}

/-- The cutoff gives an integrable characteristic without any assumption
on the expected mass of the original integrand. -/
theorem finite_stopped_characteristic (hH : ξ.Predictable H) (n : ℕ) :
    (∫⁻ ω, ∫⁻ y, ξ.characteristic
      ((beforeLevel (ξ.characteristic ∘ H) n).indicator H (y,ω)) ∂base d ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  let A := ξ.characteristic ∘ H
  have hm : Measurable A := ξ.measurable_characteristic.comp hH.measurable
  refine ne_top_of_le_ne_top (show (∫⁻ _ : Ω, (n : ℝ≥0∞) ∂P) ≠ ∞ by simp)
    (lintegral_mono fun ω => ?_)
  have hs : MeasurableSet {y | (y,ω) ∈ beforeLevel A n} :=
    (measurable_beforeLevel hm n).preimage (measurable_id.prodMk measurable_const)
  have h := stopped_mass_all A n ω
  rw [← lintegral_indicator hs] at h
  refine le_trans (lintegral_mono fun y => ?_) h
  by_cases hy : (y,ω) ∈ beforeLevel A n
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (y,ω) ∈ beforeLevel A n} from hy)]
    exact le_rfl
  · rw [indicator_of_notMem hy, ξ.characteristic_zero]
    exact zero_le

/-- The mass bound at infinity implies membership in every past interval. -/
theorem stopped_eq_of_mass_lt {ω : Ω} {n : ℕ}
    (h : (∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d) < n) (y : ST d) :
    H (y,ω) = (beforeLevel (ξ.characteristic ∘ H) n).indicator H (y,ω) := by
  obtain ⟨r, hr⟩ := exists_rat_gt y.1
  have hy : (y,ω) ∈ beforeLevel (ξ.characteristic ∘ H) n :=
    ⟨r, hr, lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) h⟩
  exact (indicator_of_mem hy H).symm

theorem approx_eq_of_path_eq (ξ : Noise d P) {ω : Ω}
    (he : ∀ y, H (y,ω) = G (y,ω)) (j : ℕ) : ξ.approx H j ω = ξ.approx G j ω := by
  simp only [approx, he]

/-- Subtracting two admissible predictable integrals gives the integral
of the difference under the second-moment bound. -/
theorem linear_of_isometry (ξ : Noise d P) (his : ξ.Isometry) : ξ.Linear := by
  let _ := ξ.isProbability
  intro H G I J hH hG hI hJ
  refine ⟨admissible_sub hH.measurable hG.measurable hI.1 hJ.1, ?_⟩
  let M := fun ω => (∫⁻ y, ξ.characteristic (H (y,ω)) ∂base d) +
    ∫⁻ y, ξ.characteristic (G (y,ω)) ∂base d
  have hm : Measurable M :=
    (ξ.measurable_characteristic.comp hH.measurable).lintegral_prod_left'.add
      (ξ.measurable_characteristic.comp hG.measurable).lintegral_prod_left'
  have hfin : ∀ᵐ ω ∂P, M ω ≠ ∞ := by
    filter_upwards [hI.1,hJ.1] with ω h₁ h₂ using ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
  have herror : TendstoInMeasure P
      (fun j ω => ξ.approx H j ω - ξ.approx G j ω - ξ.approx (H-G) j ω)
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_finite_mass hm hfin
    intro n
    let U := (beforeLevel (ξ.characteristic ∘ H) n).indicator H
    let V := (beforeLevel (ξ.characteristic ∘ G) n).indicator G
    have ht := ξ.approx_sub_tendsto his
      (hH.beforeLevel hH hI.1 n) (hG.beforeLevel hG hJ.1 n)
      (finite_stopped_characteristic hH n) (finite_stopped_characteristic hG n)
    refine ⟨_,ht,?_⟩
    intro j ω hω
    have hu : ∀ y, H (y,ω) = U (y,ω) :=
      stopped_eq_of_mass_lt (ξ := ξ) (n := n) (lt_of_le_of_lt le_self_add hω)
    have hv : ∀ y, G (y,ω) = V (y,ω) :=
      stopped_eq_of_mass_lt (ξ := ξ) (n := n) (lt_of_le_of_lt le_add_self hω)
    have hw : ∀ y, (H-G) (y,ω) = (U-V) (y,ω) := fun y =>
      congrArg₂ (· - ·) (hu y) (hv y)
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (ξ.approx_eq_of_path_eq hu j) (ξ.approx_eq_of_path_eq hv j))
      (ξ.approx_eq_of_path_eq hw j)
  have h := tendstoInMeasure_sub_real (tendstoInMeasure_sub_real hI.2 hJ.2) herror
  simpa only [sub_sub_cancel, show (fun _ : Ω => (0:ℝ)) = 0 from rfl, sub_zero] using h

end Noise

end LevyIntegration
