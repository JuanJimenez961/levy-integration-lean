module

public import LevyIntegration.StochasticExponential.Tests

@[expose] public section

/-! # Reduction of the two Itô identities to signed jump equations -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Exponential
open Ito

variable {g X Y : ℝ → ℝ} {T t : ℝ}

theorem left_comp {E : Type*} [NormedAddCommGroup E] {V : ℝ → E} {f : E → ℝ}
    (hv : IsCadlag V) (hf : Continuous f) (s : ℝ) :
    leftLim (fun t => f (V t)) s = f (leftLim V s) :=
  leftLim_eq_of_tendsto ((hf.tendsto _).comp (hv.tendsto_nhdsLT_leftLim s))

variable {μ : Measure ℝ}

theorem direct_decomposition {V : ℝ → Unit → ℝ} {D : Unit → Unit → ℝ → ℝ} {R : ℝ → ℝ}
    (hv : IsCadlag V) (h₀ : R 0 = 0)
    (h : ∀ t, 0 ≤ t → ChangeOfVariables V direct D R t μ) :
    Decomposition (growth (fun t => V t ())) R (fun s => -(D () () s / 2))
      (residual (fun t => V t ())) μ := by
  intro t ht
  have hd : leftLim (growth (fun t => V t ())) =
      fun s => Real.exp (leftLim V s ()) :=
    funext fun s => left_comp hv direct_smooth.continuous s
  have hl : leftLim (fun t => V t ()) = fun s => leftLim V s () :=
    funext fun s => left_comp hv (continuous_apply ()) s
  have he : primitive μ (fun s => leftLim (growth (fun t => V t ())) s *
      -(D () () s / 2)) t = -hessianIntegral V direct D t μ := by
    rw [hd]
    simp only [primitive,hessianIntegral,Fintype.sum_unique,hessianIntegrand,direct_hessian,
      Pi.single_eq_same,mul_one,mul_neg,mul_div_assoc',integral_neg,integral_div]
  dsimp only
  rw [primitive_zero,add_zero,h₀,sub_zero,he]
  have hh : (growth (fun t => V t ()) t - R t + -hessianIntegral V direct D t μ -
      growth (fun t => V t ()) 0) =
      direct (V t) - direct (V 0) - R t - hessianIntegral V direct D t μ := by
    unfold growth direct
    ring
  rw [hh]
  apply (h t ht).congr_fun
  intro s
  simp only [direct_derivative,direct,residual,pathDelta,hl,growth,Pi.sub_apply]

variable {V : ℝ → Bool → ℝ} {D : Bool → Bool → ℝ → ℝ}

def reduced (V : ℝ → Bool → ℝ) (s : ℝ) := reverseTest (V s)

theorem left_reduced (hv : IsCadlag V) (s : ℝ) :
    leftLim (reduced V) s = reverseTest (leftLim V s) :=
  left_comp hv reverseTest_smooth.continuous s

private theorem reverse_correction (hv : IsCadlag V) (hi : HessianIntegrable V reverseTest D t μ)
    (hd : ∀ s, 0 < s → D false true s = (1 + leftLim V s true) * D false false s ∧
      D true false s = (1 + leftLim V s true) * D false false s) :
    primitive μ (fun s => leftLim (reduced V) s * (D false false s / 2)) t =
      -hessianIntegral V reverseTest D t μ := by
  let f (i j : Bool) := hessianIntegrand V reverseTest D i j
  have he : (∑ i, ∑ j, ∫ s in Ioc 0 t, f i j s ∂μ) =
      ∫ s in Ioc 0 t, ∑ i, ∑ j, f i j s ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_finsetSum _ (fun j _ => hi i j)).symm
  rw [primitive,hessianIntegral,he,← integral_div,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨h₁,h₂⟩ := hd s hs.1
  simp only [f,Fintype.sum_bool,hessianIntegrand,reverse_hessian,Pi.single_apply,
    left_reduced hv,reverseTest,h₁,h₂]
  norm_num
  ring

theorem reverse_decomposition (hv : IsCadlag V)
    (hd : ∀ s, 0 < s → D false true s = (1 + leftLim V s true) * D false false s ∧
      D true false s = (1 + leftLim V s true) * D false false s)
    (hj : ∀ s, 0 < s → V s true - leftLim V s true =
      (1 + leftLim V s true) * (V s false - leftLim V s false))
    (h : ∀ t, 0 ≤ t → HessianIntegrable V reverseTest D t μ ∧
      ChangeOfVariables V reverseTest D (fun _ => 0) t μ) :
    Decomposition (reduced V) (fun _ => 0) (fun s => D false false s / 2)
      (fun s => leftLim (reduced V) s * factors (fun t => V t false) s) μ := by
  intro t ht
  obtain ⟨hi,hh⟩ := h t ht
  dsimp only
  rw [primitive_zero,add_zero,reverse_correction hv hi hd]
  have he : reduced V t - 0 + -hessianIntegral V reverseTest D t μ - (reduced V 0 - 0) =
      reverseTest (V t) - reverseTest (V 0) - 0 - hessianIntegral V reverseTest D t μ := by
    unfold reduced
    ring
  rw [he]
  apply hh.congr_fun
  intro s
  have hl : leftLim (fun t => V t false) s = leftLim V s false :=
    left_comp hv (continuous_apply false) s
  simp only [left_reduced hv,factors,pathDelta,hl,reverse_residual _ _ (hj s s.property.1)]

end LevyIntegration.Exponential
