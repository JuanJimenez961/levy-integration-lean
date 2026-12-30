module

public import LevyIntegration.DaniellCalculus.Equation
public import LevyIntegration.DaniellCalculus.Adapted

@[expose] public section

/-! # The signed product of an integral against a regular Daniell rule -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Ito
variable {T : ℝ} {Z : ℝ≥0 → Ω → ℝ}

open Exponential

variable {B : Ω → Ito.Bracket Unit}

theorem IsProcess.squareJumps (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, SquareJumps (realPath X ω) := by
  obtain ⟨A,ha,_⟩ := hx.variation h hr
  filter_upwards [ha] with ω hω
  intro t ht
  apply (hω.split le_rfl ht.le le_rfl).summable.congr
  intro s
  exact indicator_of_mem s.property _

def multiplier (B : Ω → Ito.Bracket Unit) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  jumpProduct X t ω * Real.exp (-(Ito.Bracket.process B () () t ω / 2))

/-- Product with all signed factors, including a possible zero. -/
def doleansDade (B : Ω → Ito.Bracket Unit) (X : ℝ≥0 → Ω → ℝ) :=
  signedExponential (Ito.Bracket.process B () ()) X

def discountRate (B : Ito.Bracket Unit) (s : ℝ) := -(B.density () () s / 2)

theorem discountRate_local (B : Ito.Bracket Unit) : LocalDensity (discountRate B) B.clock :=
  fun T _ => (((B.integrable () () T).mono_set Ioc_subset_Icc_self).div_const 2).neg

omit m in
theorem multiplier_eq (B : Ω → Ito.Bracket Unit) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    realPath (multiplier B X) ω = product (factors (realPath X ω)) *
      Exponential.correction (B ω).clock (discountRate (B ω)) := by
  funext s
  change realPath (jumpProduct X) ω s * Real.exp
    (-(Ito.Bracket.process B () () s.toNNReal ω / 2)) = _
  rw [realPath_jumpProduct,Pi.mul_apply,Exponential.correction,primitive,Ito.Bracket.process,Ito.Bracket.entry]
  unfold discountRate
  rw [integral_neg,integral_div]
  rcases le_total 0 s with hs|hs
  · rw [Real.coe_toNNReal s hs]
  simp [Real.toNNReal_of_nonpos hs,Ioc_eq_empty_of_le hs]

theorem IsProcess.multiplier_adapted (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hb : Ito.Bracket.Represents B P (vectorPath (fun _ : Unit => X))) :
    Adapted ξ.F (multiplier B X) := by
  have ha := hx.adapted h.continuous h.adapted
  intro t
  exact (jumpProduct_adapted ha (hx.cadlag h hr) (hx.squareJumps h hr) t).mul
    ((matrixBracket_adapted (fun _ => ha) hb () () t).div_const 2).neg.exp

theorem IsProcess.multiplier_cadlag (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (B : Ω → Ito.Bracket Unit) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => multiplier B X t ω) := by
  filter_upwards [hx.squareJumps h hr] with ω hs
  let _ := (B ω).atomless
  apply cadlag_of_realPath
  rw [multiplier_eq]
  exact hs.factors.cadlag.mul (discountRate_local (B ω)).continuous.isCadlag

theorem IsProcess.doleansDade_formula (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (B : Ω → Ito.Bracket Unit) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let j := fun s : Ioc (0:ℝ) (t:ℝ) => pathDelta (realPath X ω) s
      Summable (fun s => ‖ddFactor (j s) - 1‖) ∧
      Multipliable (fun s => ddFactor (j s)) ∧
      doleansDade B X t ω =
        Real.exp (X t ω - X 0 ω - (B ω).entry () () t / 2) * ∏' s, ddFactor (j s) ∧
      (doleansDade B X t ω = 0 ↔ ∃ s, j s = -1) :=
  signedExponential_formula _ hx.initial (hx.squareJumps h hr)

end SimpleRule
end LevyIntegration.Noise
