module

public import LevyIntegration.Gaussian.CellOperator
public import LevyIntegration.Gaussian.CellFubini
public import LevyIntegration.Gaussian.CellDeterministic
public import LevyIntegration.Algebra.Deterministic

@[expose] public section

/-! # Weighted convergence of Gaussian quadratic variation

The weight may be a different measurable event for every partition.
For predictable rectangles pull-out reduces the claim to deterministic
tests. Uniform bilinear bounds then give the result by density.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

namespace Cell

variable {x y : ξ.predictableL2} {A B : Set Ω} {S T D : Set (ST d)}

private theorem rect_piece (W : ξ.GaussianWhite) {s : ℝ≥0}
    (ha : MeasurableSet[ξ.F s] A) (hs : MeasurableSet S) (hf : base d S ≠ ∞)
    (htime : ∀ z ∈ S, (s:ℝ) < z.1)
    (hx : ⇑x.val =ᵐ[(base d).prod P] (S ×ˢ A).indicator (fun _ => (1:ℝ)))
    (ht : MeasurableSet T) :
    ∃ X, W.Integral (deterministic ((S ∩ T).indicator 1)) X ∧
      ⇑(W.op (restrict ht x)) =ᵐ[P] A.indicator X := by
  have hst : ξ.SimpleField (deterministic ((S ∩ T).indicator 1)) := by
    have he : deterministic (Ω := Ω) ((S ∩ T).indicator 1) =
        (Prod.fst ⁻¹' (S ∩ T)).indicator (fun _ => (1:ℝ)) := by
      funext z
      by_cases h : z.1 ∈ S ∩ T <;> simp only [deterministic,indicator,mem_preimage,h,
        ite_true,ite_false,Pi.one_apply]
    rw [he]
    exact ξ.simpleField_set (hs.inter ht) (ne_top_of_le_ne_top hf (measure_mono inter_subset_left))
  obtain ⟨X,hX⟩ := W.exists_integral hst.1 hst.finite_energy
  refine ⟨X,hX,?_⟩
  obtain ⟨_,u,hu,he⟩ := hX
  refine (W.pullout s A ha u (restrict ht x) ?_ ?_).trans he.symm.indicator
  · filter_upwards [hu] with z hz
    intro hle
    have hn : z.1 ∉ S ∩ T := fun h => (not_lt.mpr hle) (htime _ h.1)
    exact hz.symm.trans (indicator_of_notMem hn _)
  · filter_upwards [restrict_apply ht x,hx,hu] with z hz hw hv
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.1 ∈ T <;> by_cases h₃ : z.2 ∈ A <;>
      simp [hz,hw,← hv,deterministic,indicator,h₁,h₂,h₃]

private theorem rect_inner {U : Set Ω} (hu : MeasurableSet U)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hx : ⇑x.val =ᵐ[(base d).prod P] (S ×ˢ A).indicator (fun _ => (1:ℝ)))
    (hy : ⇑y.val =ᵐ[(base d).prod P] (T ×ˢ B).indicator (fun _ => (1:ℝ))) :
    (∫ z in Prod.snd ⁻¹' U, x.val z * y.val z ∂(base d).prod P) =
      ∫ _ in U ∩ (A ∩ B), (base d).real (S ∩ T) ∂P := by
  let _ := ξ.isProbability
  rw [← integral_indicator (hu.preimage measurable_snd)]
  refine Eq.trans ?_ ((integral_prod_mul (μ := base d) (ν := P)
    ((S ∩ T).indicator (fun _ => (1:ℝ)))
    ((U ∩ (A ∩ B)).indicator (fun _ => (1:ℝ)))).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hx,hy] with z hz hw
    by_cases hU : z.2 ∈ U <;> by_cases hA : z.2 ∈ A <;> by_cases hB : z.2 ∈ B <;>
      simp [hz,hw,indicator,hA,hB,hU]
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.1 ∈ T <;>
      simp [mem_prod,hA,hB,h₁,h₂]
  · rw [integral_indicator_const _ (hs.inter ht),integral_indicator_const _ (hu.inter (ha.inter hb)),
      setIntegral_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,mul_comm]


private theorem rect_limit (W : ξ.GaussianWhite) {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    {U : ℕ → Set Ω} (hu : ∀ j, MeasurableSet (U j))
    (hx : Rect D x) (hy : Rect D y) :
    Tendsto (fun j => err W (C j) (hu j) x y) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  obtain ⟨s,A,S,ha,hs,hfs,hds,hts,hx⟩ := hx
  obtain ⟨t,B,T,hb,ht,hft,hdt,htt,hy⟩ := hy
  choose X hX hX' using fun j i => rect_piece W ha hs hfs hts hx ((C j).meas i)
  choose Y hY hY' using fun j i => rect_piece W hb ht hft htt hy ((C j).meas i)
  have hA := ξ.F.le s _ ha
  have hB := ξ.F.le t _ hb
  have hlim := Integral.cell_product_limit C hf hc hs ht hds hdt hX hY
  refine squeeze_zero_norm (fun j => ?_) hlim
  let V := U j ∩ (A ∩ B)
  have hv : MeasurableSet V := (hu j).inter (hA.inter hB)
  have hi (i) : Integrable (fun ω => X j i ω * Y j i ω) P :=
    (hX j i).memLp.integrable_mul (hY j i).memLp
  have hsum : Integrable (fun ω => ∑ i, X j i ω * Y j i ω) P :=
    integrable_finsetSum _ fun i _ => hi i
  have he : err W (C j) (hu j) x y =
      ∫ ω in V, (∑ i, X j i ω * Y j i ω) - (base d).real (S ∩ T) ∂P := by
    rw [integral_sub hsum.integrableOn (integrable_const _),err,masked_inner,
      rect_inner (hu j) hA hB hs ht hx hy,integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [masked_inner,← integral_indicator (hu j),← integral_indicator hv]
    apply integral_congr_ae
    filter_upwards [hX' j i,hY' j i] with ω hx hy
    by_cases h : ω ∈ U j <;> by_cases h₁ : ω ∈ A <;> by_cases h₂ : ω ∈ B <;>
      simp [V,hx,hy,h,h₁,h₂]
  rw [he]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hsum.sub (integrable_const _)).abs
    (ae_of_all _ fun _ => abs_nonneg _)

theorem limit (W : ξ.GaussianWhite) {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    {U : ℕ → Set Ω} (hu : ∀ j, MeasurableSet (U j))
    (hx : Supported D x) (hy : Supported D y) :
    Tendsto (fun j => err W (C j) (hu j) x y) atTop (𝓝 0) := by
  refine dense_err W C hu hd y ?_ x hx
  intro u hu'
  simp_rw [err_symm W _ _ u y]
  refine dense_err W C hu hd u ?_ y hy
  exact fun v hv => rect_limit W C hf hc hu hv hu'

end Cell


/-- For a bounded simple integrand on a finite window, the sum of squared
integrals over refining disjoint cells recovers its random path energy,
even after restriction to any sequence of measurable events. -/
theorem cell_limit {D : Set (ST d)} {n : ℕ → ℕ} (C : ∀ j, CellPartition D (n j))
    (hf : base d D ≠ ∞) (hd : MeasurableSet D)
    (hc : ∀ j i, base d ((C j).cell i) ≤ ((j:ℝ≥0∞) + 1)⁻¹)
    (hs : ξ.SimpleField H) (hD : ∀ z : ST d × Ω, z.1 ∉ D → H z = 0)
    {X : ∀ j, Fin (n j) → Ω → ℝ}
    (hx : ∀ j i, W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H) (X j i))
    {A : ℕ → Set Ω} (ha : ∀ j, MeasurableSet (A j)) :
    Tendsto (fun j => (∫ ω in A j, ∑ i, X j i ω ^ 2 ∂P) -
      (∫ ω in A j, (pathEnergy H ω).toReal ∂P)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  have hm := (fieldEnergy_ne_top_iff hs.1.measurable).mp hs.finite_energy
  let x : ξ.predictableL2 := ⟨hm.toLp H,H,hs.1,hm.coeFn_toLp.symm⟩
  have he : ⇑x.val =ᵐ[(base d).prod P] H := hm.coeFn_toLp
  have hsx : Cell.Supported D x := he.mono fun z hz hn => hz.trans (hD z hn)
  refine (Cell.limit W C hf hd hc ha hsx hsx).congr (fun j => ?_)
  rw [Cell.err,Cell.masked_inner,← pathEnergy_integral (ha j) hs,
    integral_finsetSum _ (fun i _ => (hx j i).memLp.integrable_sq.integrableOn)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cell.masked_inner]
    have hg : W.Integral ((Prod.fst ⁻¹' (C j).cell i).indicator H)
        (W.op (Cell.restrict ((C j).meas i) x)) :=
      ⟨(hx j i).1,_,he.symm.indicator.trans (Cell.restrict_apply _ x).symm,EventuallyEq.rfl⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((hx j i).unique hg)] with ω hω
    rw [hω,sq]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with z hz
    rw [hz]

end LevyIntegration.Noise.GaussianWhite
