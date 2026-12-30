module

public import LevyIntegration.Ito.Covariation
public import LevyIntegration.Ito.CovariationWeight

@[expose] public section

/-! # Itô formula from unweighted coordinate covariation limits

The sole approximation hypothesis concerns raw products of coordinate
increments on subintervals. The proof supplies the Hessian weights,
the summability of jumps, and convergence of the gradient integral.
-/

open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {ι : Type*} [Fintype ι] {T : ℝ}
    {X : ℝ → ι → ℝ} {C : ContinuousBracket ι T}

/-- Product of the two coordinate increments, without any test function. -/
def incrementProduct (i j : ι) (x y : ι → ℝ) := (y i - x i) * (y j - x j)

/-- Raw interval covariation on a selected sequence of grids. -/
structure HasRawCovariationAlong (X : ℝ → ι → ℝ) (C : ContinuousBracket ι T)
    (k : ℕ → ℕ) : Prop where
  positive : 0 < T
  cadlag : IsCadlag X
  intervals : ∀ i j, IntervalLimitsAlong T (cellValue T X (incrementProduct i j))
    C.clock (C.density i j) (jumpValue T X (incrementProduct i j)) k

structure HasRawCovariation (X : ℝ → ι → ℝ) (C : ContinuousBracket ι T) : Prop where
  positive : 0 < T
  cadlag : IsCadlag X
  intervals : ∀ i j, IntervalLimits T (cellValue T X (incrementProduct i j))
    C.clock (C.density i j) (jumpValue T X (incrementProduct i j))

variable {k : ℕ → ℕ}

theorem HasRawCovariation.along (h : HasRawCovariation X C) (hk : StrictMono k) :
    HasRawCovariationAlong X C k :=
  ⟨h.positive, h.cadlag, fun i j => (h.intervals i j).along hk⟩

theorem HasRawCovariationAlong.bounded_energy (h : HasRawCovariationAlong X C k) :
    EnergyAlong T X k := by
  apply energyAlong_of_diagonal
  intro i
  have hl := h.intervals i i 0 T le_rfl h.positive.le le_rfl
  have he : taggedSum T (cellValue T X (incrementProduct i i))
      ((Ico 0 T).indicator (fun _ => 1)) = gridSum T X (incrementProduct i i) := by
    funext n
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt := Finset.mem_range.mp hk
    have hm : itoNode T n k ∈ Ico 0 T := ⟨(itoNode_mem h.positive hlt.le).1,by
      simpa using (itoNode_mono h.positive n) hlt⟩
    rw [indicator_of_mem hm,one_mul]
  rw [he] at hl
  exact hl.bddAbove_range

theorem HasRawCovariation.bounded_energy (h : HasRawCovariation X C) :
    BoundedGridEnergy T X :=
  (h.along strictMono_id).bounded_energy

omit [Fintype ι] in
private theorem product_mul (i j : ι) (w : (ι → ℝ) → ℝ) (x y : ι → ℝ) :
    coordinateProduct i j w x y = w x * incrementProduct i j x y := mul_assoc _ _ _

private theorem incrementProduct_bound (i j : ι) (x y : ι → ℝ) :
    ‖incrementProduct i j x y‖ ≤ ‖y-x‖ ^ 2 := by
  rw [incrementProduct,norm_mul,sq]
  exact mul_le_mul (norm_le_pi_norm (y-x) i) (norm_le_pi_norm (y-x) j)
    (norm_nonneg _) (norm_nonneg _)

/-- Recover convergence against all continuous functions of the left state. -/
theorem HasRawCovariationAlong.weighted (h : HasRawCovariationAlong X C k)
    (hk : StrictMono k) (i j : ι) (w : (ι → ℝ) → ℝ) (hw : Continuous w) :
      IntegrableOn (fun s => w (leftLim X s) * C.density i j s) (Ioc 0 T) C.clock ∧
      Tendsto (gridSum T X (coordinateProduct i j w) ∘ k) atTop
        (𝓝 (C.weighted X i j w + ∑' s, jumpValue T X (coordinateProduct i j w) s)) := by
  obtain ⟨K,_,hK⟩ := h.bounded_energy
  have hj : Summable (jumpValue T X (incrementProduct i j)) :=
    Summable.of_norm_bounded (h.bounded_energy.summable_sq hk h.positive h.cadlag)
      (fun s => incrementProduct_bound i j _ _)
  have hp (n) : ∑ l ∈ Finset.range (k n+1),
      ‖cellValue T X (incrementProduct i j) (k n) l‖ ≤ K :=
    (Finset.sum_le_sum (s := Finset.range (k n+1))
      (fun l _ => incrementProduct_bound i j (X (itoNode T (k n) l))
        (X (itoNode T (k n) (l+1))))).trans (hK n)
  have ht := (h.intervals i j).weighted h.positive
    ((C.integrable i j).mono_set Ioc_subset_Icc_self) hj hp (h.cadlag.continuous_comp hw)
  have he : leftLim (w ∘ X) = fun s => w (leftLim X s) := by
    funext s
    exact leftLim_eq_of_tendsto ((hw.tendsto _).comp (h.cadlag.tendsto_nhdsLT_leftLim s))
  rw [he] at ht
  have he' : taggedSum T (cellValue T X (incrementProduct i j)) (w ∘ X) =
      gridSum T X (coordinateProduct i j w) := by
    funext n
    exact Finset.sum_congr rfl fun k _ => (product_mul i j w _ _).symm
  rw [he'] at ht
  refine ⟨ht.1,?_⟩
  simpa only [ContinuousBracket.weighted,jumpValue,product_mul] using ht.2

/-- The Itô limit from raw interval convergence along a subsequence. -/
theorem HasRawCovariationAlong.ito_limit [DecidableEq ι] (h : HasRawCovariationAlong X C k)
    (hk : StrictMono k) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Summable (jumpValue T X (nonlinear f)) ∧
    Tendsto (gradientSums T X f ∘ k) atTop (𝓝 (f (X T) - f (X 0) -
      C.contract X (hessian f) / 2 - ∑' s, jumpValue T X (nonlinear f) s)) :=
  h.bounded_energy.ito_limit hk h.positive h.cadlag hf
    (fun i j => (h.weighted hk i j _
      (((continuous_hessian hf).clm_apply continuous_const).clm_apply continuous_const)).2)

theorem HasRawCovariation.weighted (h : HasRawCovariation X C) : HasCovariation X C := by
  have both := (h.along strictMono_id).weighted strictMono_id
  exact ⟨h.positive,h.cadlag,fun i j w hw => (both i j w hw).1,
    fun i j w hw => (both i j w hw).2⟩

/-- Multivariate formula with general continuous covariation and arbitrary
jumps. Both the linear limit and the jump correction are constructed. -/
theorem HasRawCovariation.ito [DecidableEq ι] (h : HasRawCovariation X C)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ I : ℝ, Tendsto (gradientSums T X f) atTop (𝓝 I) ∧
      HasSum (fun s : Ioc 0 T => f (X s) - f (leftLim X s) -
        fderiv ℝ f (leftLim X s) (X s - leftLim X s))
        (f (X T) - f (X 0) - I - C.contract X (hessian f) / 2) := by
  have ht := (h.weighted.ito_limit hf).2
  exact ⟨_,ht,h.weighted.ito hf ht⟩

end LevyIntegration.Ito
