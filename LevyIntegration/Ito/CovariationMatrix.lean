module

public import LevyIntegration.Ito.CovariationGrid

@[expose] public section

/-! # Continuous quadratic covariation on a finite time interval

The continuous part is represented by matrix densities against a common
atomless clock. The clock is allowed to be singular with respect to time.
The pathwise criterion tests scalar products of coordinate increments.
The left-endpoint weights are continuous functions of the state.
-/

open MeasureTheory Set Filter Function Metric
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {ι : Type*} {T : ℝ}

/-- Common clock and matrix density for the continuous part of a bracket. -/
structure ContinuousBracket (ι : Type*) (T : ℝ) where
  clock : Measure ℝ
  atomless : NullSingletonClass clock
  density : ι → ι → ℝ → ℝ
  integrable : ∀ i j, IntegrableOn (density i j) (Icc 0 T) clock

def ContinuousBracket.entry (C : ContinuousBracket ι T) (i j : ι) (t : ℝ) :=
  ∫ s in Ioc 0 t, C.density i j s ∂C.clock

theorem ContinuousBracket.continuous_entry (C : ContinuousBracket ι T) (i j : ι) :
    ContinuousOn (C.entry i j) (Icc 0 T) := by
  let _ := C.atomless
  exact intervalIntegral.continuousOn_primitive (C.integrable i j)

/-- The weight is evaluated at the left endpoint, also on jump cells. -/
def coordinateProduct (i j : ι) (w : (ι → ℝ) → ℝ) (x y : ι → ℝ) :=
  w x * (y i - x i) * (y j - x j)

def ContinuousBracket.weighted (C : ContinuousBracket ι T) (X : ℝ → ι → ℝ)
    (i j : ι) (w : (ι → ℝ) → ℝ) :=
  ∫ s in Ioc 0 T, w (leftLim X s) * C.density i j s ∂C.clock

variable [Fintype ι]

/-- Weighted quadratic variation along the grids, separated into its
continuous part and the products of actual jumps. -/
structure HasCovariation (X : ℝ → ι → ℝ) (C : ContinuousBracket ι T) : Prop where
  positive : 0 < T
  cadlag : IsCadlag X
  weighted_integrable : ∀ (i j : ι) (w : (ι → ℝ) → ℝ), Continuous w →
    IntegrableOn (fun s => w (leftLim X s) * C.density i j s) (Ioc 0 T) C.clock
  quadratic_limit : ∀ (i j : ι) (w : (ι → ℝ) → ℝ), Continuous w →
    Tendsto (gridSum T X (coordinateProduct i j w)) atTop
      (𝓝 (C.weighted X i j w + ∑' s, jumpValue T X (coordinateProduct i j w) s))

variable {X : ℝ → ι → ℝ} {C : ContinuousBracket ι T}

theorem HasCovariation.entry_limit (h : HasCovariation X C) (i j : ι) :
    Tendsto (gridSum T X (fun x y => (y i - x i) * (y j - x j))) atTop
      (𝓝 (C.entry i j T + ∑' s : Ioc 0 T,
        (X s i - leftLim X s i) * (X s j - leftLim X s j))) := by
  have he : coordinateProduct i j (fun _ => 1) =
      fun x y => (y i - x i) * (y j - x j) := by
    funext x y
    simp [coordinateProduct]
  simpa only [he,one_mul,ContinuousBracket.weighted,ContinuousBracket.entry,
    jumpValue] using h.quadratic_limit i j (fun _ => 1) continuous_const


variable {k : ℕ → ℕ}

theorem energyAlong_of_diagonal
    (hd : ∀ i : ι, BddAbove (range (gridSum T X
      (fun x y => (y i - x i) * (y i - x i)) ∘ k))) : EnergyAlong T X k := by
  choose B hb using hd
  refine ⟨max 1 (∑ i, B i),zero_lt_one.trans_le (le_max_left _ _),fun n => ?_⟩
  have hsum (v : ι → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i * v i := by
    have hn : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [← Real.sqrt_le_sqrt_iff hn,Real.sqrt_sq (norm_nonneg _)]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs,sq]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => gridSum T X (fun x y => (y i - x i) * (y i - x i)) (k n))
    (fun i _ => hb i (mem_range_self n)))
  unfold gridSum
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_le_sum fun r _ => hsum (X (itoNode T (k n) (r+1)) - X (itoNode T (k n) r))

theorem bounded_energy_of_diagonal
    (hd : ∀ i : ι, BddAbove (range (gridSum T X
      (fun x y => (y i - x i) * (y i - x i))))) : BoundedGridEnergy T X :=
  energyAlong_of_diagonal (k := id) hd

theorem HasCovariation.bounded_energy (h : HasCovariation X C) : BoundedGridEnergy T X :=
  bounded_energy_of_diagonal fun i => (h.entry_limit i i).bddAbove_range

theorem EnergyAlong.summable_product (h : EnergyAlong T X k) (hk : StrictMono k)
    (hT : 0 < T) (hc : IsCadlag X) (i j : ι)
    {w : (ι → ℝ) → ℝ} (hw : Continuous w) :
    Summable (jumpValue T X (coordinateProduct i j w)) := by
  apply h.summable_jumps hk hT hc
  · unfold uncurry coordinateProduct
    fun_prop
  intro R
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ι → ℝ) R).exists_bound_of_continuousOn
    (f := w) hw.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x y hx _ => ?_⟩
  have hb : ‖w x‖ ≤ max B 0 := (hB x (by simpa using hx)).trans (le_max_left _ _)
  rw [coordinateProduct,norm_mul,norm_mul,sq,← mul_assoc]
  gcongr
  · exact norm_le_pi_norm (y-x) i
  · exact norm_le_pi_norm (y-x) j

theorem HasCovariation.summable_product (h : HasCovariation X C) (i j : ι)
    {w : (ι → ℝ) → ℝ} (hw : Continuous w) :
    Summable (jumpValue T X (coordinateProduct i j w)) :=
  EnergyAlong.summable_product (k := id) h.bounded_energy strictMono_id h.positive h.cadlag i j hw

variable [DecidableEq ι]

/-- Hessian contraction against the full matrix of continuous covariations. -/
def ContinuousBracket.contract (C : ContinuousBracket ι T) (X : ℝ → ι → ℝ)
    (A : (ι → ℝ) → BilinearForm (ι → ℝ)) :=
  ∑ i, ∑ j, C.weighted X i j (fun x => A x (Pi.single i 1) (Pi.single j 1))

def bilinearStep (A : (ι → ℝ) → BilinearForm (ι → ℝ)) (x y : ι → ℝ) :=
  A x (y - x) (y - x)

private theorem expand_bilinear (A : BilinearForm (ι → ℝ)) (v : ι → ℝ) :
    A v v = ∑ i, ∑ j, A (Pi.single i 1) (Pi.single j 1) * v i * v j := by
  have he : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = A (∑ i, v i • (Pi.single i 1 : ι → ℝ))
          (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := by rw [he]
    _ = _ := by
      rw [map_sum A, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
      ring

theorem EnergyAlong.bilinear_limit (h : EnergyAlong T X k) (hk : StrictMono k)
    (hT : 0 < T) (hc : IsCadlag X)
    {A : (ι → ℝ) → BilinearForm (ι → ℝ)} (ha : Continuous A)
    (hlim : ∀ i j : ι,
      let w := fun x => A x (Pi.single i 1) (Pi.single j 1)
      Tendsto (gridSum T X (coordinateProduct i j w) ∘ k) atTop
        (𝓝 (C.weighted X i j w + ∑' s, jumpValue T X (coordinateProduct i j w) s))) :
    Summable (jumpValue T X (bilinearStep A)) ∧
    Tendsto (gridSum T X (bilinearStep A) ∘ k) atTop
      (𝓝 (C.contract X A + ∑' s, jumpValue T X (bilinearStep A) s)) := by
  let w := fun (p : ι × ι) x => A x (Pi.single p.1 1) (Pi.single p.2 1)
  have hw (p) : Continuous (w p) := (ha.clm_apply continuous_const).clm_apply continuous_const
  let g := fun p : ι × ι => coordinateProduct p.1 p.2 (w p)
  have he (x y : ι → ℝ) : bilinearStep A x y = ∑ p, g p x y := by
    rw [bilinearStep,expand_bilinear,Fintype.sum_prod_type]
    rfl
  have hs (p) : Summable (jumpValue T X (g p)) :=
    h.summable_product hk hT hc p.1 p.2 (hw p)
  have hj : jumpValue T X (bilinearStep A) =
      fun s => ∑ p, jumpValue T X (g p) s := by
    funext s
    exact he _ _
  have ht := tendsto_finsetSum Finset.univ fun p (_ : p ∈ (Finset.univ : Finset (ι × ι))) =>
    hlim p.1 p.2
  rw [hj]
  refine ⟨summable_sum (fun p _ => hs p),?_⟩
  rw [Summable.tsum_finsetSum (fun p _ => hs p)]
  simp only [Finset.sum_add_distrib] at ht
  have he' : C.contract X A = ∑ p : ι × ι, C.weighted X p.1 p.2 (w p) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [he']
  apply ht.congr
  intro n
  simp only [Function.comp_apply]
  unfold gridSum cellValue
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => (he _ _).symm

theorem HasCovariation.bilinear_limit (h : HasCovariation X C)
    {A : (ι → ℝ) → BilinearForm (ι → ℝ)} (ha : Continuous A) :
    Summable (jumpValue T X (bilinearStep A)) ∧
    Tendsto (gridSum T X (bilinearStep A)) atTop
      (𝓝 (C.contract X A + ∑' s, jumpValue T X (bilinearStep A) s)) :=
  EnergyAlong.bilinear_limit (k := id) h.bounded_energy strictMono_id h.positive h.cadlag ha
    (fun i j => h.quadratic_limit i j _ ((ha.clm_apply continuous_const).clm_apply continuous_const))

end LevyIntegration.Ito
