module

public import LevyIntegration.StochasticExponential.Pair
public import LevyIntegration.Calculus.White

@[expose] public section

/-! # The continuous exponential and scalar integration for Gaussian drivers -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

namespace GaussianWhite

variable {W : ξ.GaussianWhite}

theorem LocalIntegral.congr_ae {I J : Ω → ℝ} (hi : W.LocalIntegral H I)
    (hj : W.LocalIntegral G J) (he : H =ᵐ[(base d).prod P] G) : I =ᵐ[P] J := by
  let _ := ξ.isProbability
  have hswap : MeasurePreserving Prod.swap (P.prod (base d)) ((base d).prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h : ∀ᵐ ω ∂P, ∀ᵐ y ∂base d, H (y,ω) = G (y,ω) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  filter_upwards [h,hi.locality hj] with ω hω hloc
  exact hloc hω

theorem IsProcess.weight (hx : W.IsProcess H X) (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) :
    ∃ I, W.LocalIntegral (upTo T.toNNReal (lag d Y * H)) I ∧
      TendstoInMeasure P (fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n) atTop I :=
  W.laws.scalar_sums hx.predictable hx.value ha hc hT

theorem no_factors {U : ℝ → ℝ} (hu : Continuous U) :
    SquareJumps U ∧ product (factors U) = fun _ => 1 := by
  have hd : pathDelta U = 0 := by
    funext s
    have hl : leftLim U s = U s := leftLim_eq_of_tendsto hu.continuousWithinAt.tendsto
    simp [pathDelta,hl]
  refine ⟨fun t _ => by simp [hd],?_⟩
  funext t
  have he : factors U = 0 := by funext s; simp [factors,hd,ddFactor]
  simp [product,he]

theorem continuous_change {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℝ → ι → ℝ}
    {D : ι → ι → ℝ → ℝ} {f : (ι → ℝ) → ℝ} {R : ℝ → ℝ} (hv : Continuous V)
    (h : f (V T) = f (V 0) + R T + hessianIntegral V f D T) :
    ChangeOfVariables V f D R T := by
  have hl (s : ℝ) : leftLim V s = V s := leftLim_eq_of_tendsto hv.continuousWithinAt.tendsto
  simp [ChangeOfVariables,hl,h]
  convert hasSum_zero (α := ℝ) using 1
  ring

def discount (H : Field d Ω) (t : ℝ≥0) (ω : Ω) := Real.exp (-(bracket H H t ω / 2))

def exponential (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  discount H t ω * Real.exp (X t ω)

omit m in
theorem exponential_eq (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    exponential H X t ω = Real.exp (X t ω - bracket H H t ω / 2) := by
  rw [exponential,discount,← Real.exp_add,add_comm,sub_eq_add_neg]

omit m in
theorem exponential_pos (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < exponential H X t ω := by
  rw [exponential_eq]
  exact Real.exp_pos _

theorem discount_adapted (hp : ξ.Predictable H) : Adapted ξ.F (discount H) :=
  fun t => ((bracket_adapted hp hp t).div_const 2).neg.exp

theorem IsProcess.discount_rule (hx : W.IsProcess H X) :
    ∀ᵐ ω ∂P, LocalDensity (fun s => -(density H H ω s / 2)) ∧
      realPath (discount H) ω = Exponential.correction (fun s => -(density H H ω s / 2)) := by
  filter_upwards [primitive_density hx.predictable hx.finite] with ω hω
  refine ⟨fun T ht => (hω.1 T ht).neg,?_⟩
  funext s
  change Real.exp (-(realPath (bracket H H) ω s / 2)) = _
  rw [← hω.2,Exponential.correction,primitive,primitive,integral_neg]

theorem IsProcess.discount_continuous (hx : W.IsProcess H X) :
    ∀ᵐ ω ∂P, Continuous (fun t => discount H t ω) := by
  filter_upwards [hx.discount_rule] with ω hω
  have h : Continuous (realPath (discount H) ω) := hω.2.symm ▸ hω.1.continuous
  simpa only [realPath,comp_def,Real.toNNReal_coe] using h.comp NNReal.continuous_coe

/-- Right-continuous solutions of the Gaussian equation in the localized
Daniell domain. The solution will automatically have continuous paths a.s. -/
structure SolvesExponential (W : ξ.GaussianWhite) (H : Field d Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop where
  equation : W.IsProcess (lag d Y * H) (fun t ω => Y t ω - 1)
  right : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Y t ω)

end GaussianWhite
end LevyIntegration.Noise
