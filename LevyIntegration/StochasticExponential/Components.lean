module

public import LevyIntegration.StochasticExponential.Reduction
public import LevyIntegration.StochasticExponential.Adapted
public import LevyIntegration.Pair.Ito
public import LevyIntegration.Pair.Version

@[expose] public section

/-! # The signed stochastic exponential with separate jump and Gaussian integrands -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

/-- Signed product associated to a driver and a cumulative continuous bracket. -/
def signedExponential (A X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  jumpProduct X t ω * Real.exp (-(A t ω / 2)) * Real.exp (X t ω)

theorem signedExponential_formula (A : ℝ≥0 → Ω → ℝ) (hx : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hh : ∀ᵐ ω ∂P, SquareJumps (realPath X ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
      Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
      Multipliable (fun s => ddFactor (j s)) ∧
      signedExponential A X t ω =
        Real.exp (X t ω - X 0 ω - A t ω / 2) *
          ∏' s, ddFactor (j s) ∧
      (signedExponential A X t ω = 0 ↔ ∃ s, j s = -1) := by
  filter_upwards [hx,hh] with ω h₀ hs
  intro t
  let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
  have hj : Summable (fun s => j s ^ 2) := by
    rcases eq_or_lt_of_le t.property with ht|ht
    · let : IsEmpty (Ioc (0:ℝ) (t:ℝ)) := ⟨fun s => (s.property.1.trans_le s.property.2).ne ht⟩
      let : Fintype (Ioc (0:ℝ) (t:ℝ)) := Fintype.ofIsEmpty
      exact (hasSum_fintype _).summable
    exact hs _ ht
  obtain ⟨ha,hb,hc⟩ := ddFactor_signed hj
  have he : signedExponential A X t ω =
      Real.exp (X t ω - X 0 ω - A t ω / 2) *
        ∏' s, ddFactor (j s) := by
    rw [signedExponential,jumpProduct,product_subtype,h₀,sub_zero,
      sub_eq_add_neg,Real.exp_add]
    simp only [factors,j,add_comm (1:ℝ),sub_add_cancel]
    ring
  exact ⟨ha,hb,he,by rw [he,mul_eq_zero,or_iff_right (Real.exp_ne_zero _),hc]⟩

namespace GaussianWhite

theorem primitive_density (hp : ξ.Predictable H) (he : LocallyFiniteEnergy H P) :
    ∀ᵐ ω ∂P, LocalDensity (fun s => density H H ω s / 2) ∧
      ∀ t : ℝ, primitive volume (fun s => density H H ω s / 2) t =
        realPath (bracket H H) ω t / 2 := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    bracket_density hp hp he he (show (0:ℝ) ≤ n by positivity)] with ω hω
  constructor
  · intro T _
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact ((hω n).1.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hn.le))).div_const 2
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have ht : (t.toNNReal:ℝ) ∈ Icc 0 (n:ℝ) := by
    rw [Real.toNNReal,NNReal.coe_mk]
    exact ⟨le_max_right _ _,max_le hn.le (Nat.cast_nonneg _)⟩
  have h := (hω n).2 _ ht
  simp only [realPath,Real.toNNReal_coe] at h
  rw [primitive,realPath,h]
  simp only [integral_div]
  rcases le_total 0 t with ht|ht
  · rw [Real.coe_toNNReal _ ht]
  simp [Real.toNNReal_of_nonpos ht,Ioc_eq_empty_of_le ht]

variable {W : ξ.GaussianWhite}

theorem PairProcess.zero (hx : W.PairProcess H G X) : ∀ᵐ ω ∂P, X 0 ω = 0 := hx.initial

theorem PairProcess.squareJumps (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, SquareJumps (realPath X ω) :=
  squareJumps_of_slices hx.jumpField hx.finite.1 (hx.jumps hr)

def pairHalfDensity (G : Field d Ω) (ω : Ω) (s : ℝ) :=
  density G G ω s / 2

def pairMultiplier (G : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  jumpProduct X t ω * Real.exp (-(bracket G G t ω / 2))

/-- The driver starts at zero. The product includes every signed jump up to
and including the observation time. The bracket uses only the Gaussian part. -/
def pairExponential (G : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  pairMultiplier G X t ω * Real.exp (X t ω)

theorem PairProcess.density (hx : W.PairProcess H G X) :
    ∀ᵐ ω ∂P, LocalDensity (pairHalfDensity G ω) ∧
      ∀ t : ℝ, primitive volume (pairHalfDensity G ω) t =
        realPath (bracket G G) ω t / 2 := by
  exact primitive_density hx.gaussianField hx.finite.2

theorem PairProcess.multiplier_adapted (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Adapted ξ.F (pairMultiplier G X) := by
  have hp := hx.gaussianField
  intro t
  exact (jumpProduct_adapted hx.adapted (hx.cadlag hr) (hx.squareJumps hr) t).mul
    ((bracket_adapted hp hp t).div_const 2).neg.exp

theorem PairProcess.exponential_adapted (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Adapted ξ.F (pairExponential G X) := by
  intro t
  exact (hx.multiplier_adapted hr t).mul (hx.adapted t).exp

theorem PairProcess.correction (hx : W.PairProcess H G X) :
    ∀ᵐ ω ∂P, LocalDensity (fun s => -pairHalfDensity G ω s) ∧
      realPath (pairMultiplier G X) ω = product (factors (realPath X ω)) *
        Exponential.correction volume (fun s => -pairHalfDensity G ω s) := by
  filter_upwards [hx.density] with ω hω
  refine ⟨fun T ht => (hω.1 T ht).neg,?_⟩
  funext s
  change realPath (jumpProduct X) ω s * Real.exp
    (-(realPath (bracket G G) ω s / 2)) = _
  rw [realPath_jumpProduct,← hω.2,Pi.mul_apply,Exponential.correction,primitive,primitive,integral_neg]

theorem PairProcess.multiplier_cadlag (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => pairMultiplier G X t ω) := by
  filter_upwards [hx.correction,hx.squareJumps hr] with ω hc hs
  apply cadlag_of_realPath
  rw [hc.2]
  exact hs.factors.cadlag.mul hc.1.continuous.isCadlag

theorem PairProcess.exponential_cadlag (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => pairExponential G X t ω) := by
  filter_upwards [hx.multiplier_cadlag hr,hx.cadlag hr] with ω hk hu
  exact hk.mul (hu.continuous_comp Real.continuous_exp)

theorem PairProcess.formula (hx : W.PairProcess H G X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
      Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
      Multipliable (fun s => ddFactor (j s)) ∧
      pairExponential G X t ω =
        Real.exp (X t ω - X 0 ω - bracket G G t ω / 2) *
          ∏' s, ddFactor (j s) ∧
      (pairExponential G X t ω = 0 ↔ ∃ s, j s = -1) :=
  signedExponential_formula _ hx.zero (hx.squareJumps hr)

end GaussianWhite
end LevyIntegration.Noise
