module

public import LevyIntegration.StochasticExponential.Reduction
public import LevyIntegration.StochasticExponential.Adapted

@[expose] public section

/-! # The signed stochastic exponential of a mixed Lévy integral -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

omit m in
theorem upTo_initial (H : Field d Ω) : upTo 0 H = 0 := by
  funext z
  simp [upTo,indicator,show ¬(0 < z.1.1 ∧ z.1.1 ≤ 0) from fun h => h.1.not_ge h.2]

namespace GaussianWhite

theorem primitive_density (hp : ξ.Predictable H) (he : LocallyFiniteEnergy H P) :
    ∀ᵐ ω ∂P, LocalDensity (fun s => density H H ω s / 2) ∧
      ∀ t : ℝ, primitive (fun s => density H H ω s / 2) t =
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

end GaussianWhite

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem IsProcess.initial (hx : B.IsProcess H X) : ∀ᵐ ω ∂P, X 0 ω = 0 := hx.zero

def halfDensity (B : ξ.MixedBasis) (H : Field d Ω) (ω : Ω) (s : ℝ) :=
  density (B.σ • H) (B.σ • H) ω s / 2

def multiplier (B : ξ.MixedBasis) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  jumpProduct X t ω * Real.exp (-(bracket (B.σ • H) (B.σ • H) t ω / 2))

/-- The driver starts at zero. The product includes every signed jump up to
and including the observation time. The bracket uses only the Gaussian part. -/
def stochasticExponential (B : ξ.MixedBasis) (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  B.multiplier H X t ω * Real.exp (X t ω)

theorem IsProcess.density (hx : B.IsProcess H X) :
    ∀ᵐ ω ∂P, LocalDensity (B.halfDensity H ω) ∧
      ∀ t : ℝ, primitive (B.halfDensity H ω) t =
        realPath (bracket (B.σ • H) (B.σ • H)) ω t / 2 := by
  exact primitive_density (hx.predictable.smul B.σ) (((B.locally_iff hx.predictable).mp hx.locally).2)

theorem IsProcess.multiplier_adapted (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Adapted ξ.F (B.multiplier H X) := by
  have hp := hx.predictable.smul B.σ
  intro t
  exact (jumpProduct_adapted hx.adapted (hx.cadlag hr) (hx.squareJumps hr) t).mul
    ((bracket_adapted hp hp t).div_const 2).neg.exp

theorem IsProcess.exponential_adapted (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    Adapted ξ.F (B.stochasticExponential H X) := by
  intro t
  exact (hx.multiplier_adapted hr t).mul (hx.adapted t).exp

theorem IsProcess.correction (hx : B.IsProcess H X) :
    ∀ᵐ ω ∂P, LocalDensity (fun s => -B.halfDensity H ω s) ∧
      realPath (B.multiplier H X) ω = product (factors (realPath X ω)) *
        Exponential.correction (fun s => -B.halfDensity H ω s) := by
  filter_upwards [hx.density] with ω hω
  refine ⟨fun T ht => (hω.1 T ht).neg,?_⟩
  funext s
  change realPath (jumpProduct X) ω s * Real.exp
    (-(realPath (bracket (B.σ • H) (B.σ • H)) ω s / 2)) = _
  rw [realPath_jumpProduct,← hω.2,Pi.mul_apply,Exponential.correction,primitive,primitive,integral_neg]

theorem IsProcess.multiplier_cadlag (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => B.multiplier H X t ω) := by
  filter_upwards [hx.correction,hx.squareJumps hr] with ω hc hs
  apply cadlag_of_realPath
  rw [hc.2]
  exact hs.factors.cadlag.mul hc.1.continuous.isCadlag

theorem IsProcess.exponential_cadlag (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => B.stochasticExponential H X t ω) := by
  filter_upwards [hx.multiplier_cadlag hr,hx.cadlag hr] with ω hk hu
  exact hk.mul (hu.continuous_comp Real.continuous_exp)

theorem IsProcess.formula (hx : B.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
      Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
      Multipliable (fun s => ddFactor (j s)) ∧
      B.stochasticExponential H X t ω =
        Real.exp (X t ω - X 0 ω - bracket (B.σ • H) (B.σ • H) t ω / 2) *
          ∏' s, ddFactor (j s) ∧
      (B.stochasticExponential H X t ω = 0 ↔ ∃ s, j s = -1) := by
  filter_upwards [hx.initial,hx.squareJumps hr] with ω h₀ hs
  intro t
  let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
  have hj : Summable (fun s => j s ^ 2) := by
    rcases eq_or_lt_of_le t.property with ht|ht
    · let : IsEmpty (Ioc (0:ℝ) (t:ℝ)) := ⟨fun s => (s.property.1.trans_le s.property.2).ne ht⟩
      let : Fintype (Ioc (0:ℝ) (t:ℝ)) := Fintype.ofIsEmpty
      exact (hasSum_fintype _).summable
    exact hs _ ht
  obtain ⟨ha,hb,hc⟩ := ddFactor_signed hj
  have he : B.stochasticExponential H X t ω =
      Real.exp (X t ω - X 0 ω - bracket (B.σ • H) (B.σ • H) t ω / 2) *
        ∏' s, ddFactor (j s) := by
    rw [stochasticExponential,multiplier,jumpProduct,product_subtype,h₀,sub_zero,
      sub_eq_add_neg,Real.exp_add]
    simp only [factors,j,add_comm (1:ℝ),sub_add_cancel]
    ring
  exact ⟨ha,hb,he,by rw [he,mul_eq_zero,or_iff_right (Real.exp_ne_zero _),hc]⟩

end MixedBasis
end LevyIntegration.Noise
