module

public import LevyIntegration.StochasticExponential.Jump

@[expose] public section

/-! # Signed equation driven by a general pure-jump Lévy integral with drift -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

private theorem jump_exp_driver (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ R, ξ.IsIntegralProcess (gradientField (fun _ : Unit => X) direct (fun _ => H)) R ∧
      ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
        (fun _ => 0) (residual (realPath X ω)) := by
  obtain ⟨R,hR,_,_,h⟩ := exists_jump_ito_process (V := fun _ : Unit => X)
    (F := fun _ => H) (fun _ => hp) (fun _ => hx) (fun _ => hr) direct_smooth
  refine ⟨R,hR,?_⟩
  filter_upwards [h,hx.cadlag hp hr,hR.initial] with ω hi hc h₀
  have hv := vectorPath_cadlag (V := fun _ : Unit => X) (ω := ω) (fun _ => hc)
  have h' : ∀ t, 0 ≤ t → ChangeOfVariables (vectorPath (fun _ : Unit => X) ω)
      direct (fun _ _ _ => 0) (realPath R ω) t := by
    intro t ht
    simpa [ChangeOfVariables,hessianIntegral,hessianIntegrand] using hi t ht
  have hd := direct_decomposition hv (by simp [realPath,h₀]) h'
  simp only [zero_div,neg_zero] at hd
  exact hd

theorem IsIntegralProcess.jump_equation (hx : ξ.IsIntegralProcess H X) (hp : ξ.Predictable H)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ξ.SolvesJumpExponential H (jumpExponential X) := by
  have hu := hx.cadlag hp hr
  have hs := hx.squareJumps hp hr
  have ha := jumpProduct_adapted (hx.adapted hp) hu hs
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun t => jumpProduct X t ω) := by
    filter_upwards [hs] with ω hω
    apply cadlag_of_realPath
    rw [realPath_jumpProduct]
    exact hω.factors.cadlag
  have hay : Adapted ξ.F (jumpExponential X) :=
    fun t => (ha t).mul ((hx.adapted hp t).exp)
  have hcy : ∀ᵐ ω ∂P, IsCadlag (fun t => jumpExponential X t ω) := by
    filter_upwards [hc,hu] with ω hk hx'
    exact hk.mul (hx'.continuous_comp Real.continuous_exp)
  obtain ⟨R,hR,hj⟩ := jump_exp_driver hx hp hr
  have hg := gradientField_predictable (F := fun _ : Unit => H) (V := fun _ => X)
    (fun _ => hp) (fun _ => hx.adapted hp) (direct_smooth.of_le (by norm_num))
  refine ⟨hay,hcy.mono (fun _ h => h.isRightContinuous),fun t => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,upTo_initial]
    refine ⟨ξ.isIntegral_zero.1,ξ.isIntegral_zero.2.congr_right ?_⟩
    filter_upwards [hx.initial] with ω hω
    simp [jumpExponential,jumpProduct,hω]
  have ht' : 0 < (t:ℝ) := ht
  obtain ⟨I,hi,htI⟩ := hR.weight hg ha hc ht'
  obtain ⟨J,hj',_⟩ := hx.weight hp hay hcy ht'
  have he := hj'.congr_ae hi (((lag_predictable hay).mul hp).upTo _)
    (((lag_predictable ha).mul hg).upTo _) (upTo_congr_path (by
      filter_upwards [hc,hu] with ω hk hu'
      exact fun _ hs' x => (lag_exp hk hu' H hs' x).symm) _)
  rw [Real.toNNReal_coe] at hj'
  refine ⟨hj'.1,hj'.2.congr_right (he.trans ?_)⟩
  obtain ⟨k,hk,hl⟩ := htI.exists_seq_tendsto_ae
  filter_upwards [hl,hj,hu,hx.initial,hs] with ω h h' hu' h₀ hs'
  have hz : LocalDensity (fun _ => 0) := fun _ _ => integrableOn_zero
  have hl' := forward_rule (realPath_cadlag hu') (by simp [realPath,h₀]) hz hs' h' ht'
  simp only [Exponential.correction,Exponential.primitive,integral_zero,Real.exp_zero,mul_one] at hl'
  have he' : jumpExponential X t ω =
      product (factors (realPath X ω)) t * growth (realPath X ω) t := by
    simp [jumpExponential,jumpProduct,growth,realPath]
  rw [he']
  apply tendsto_nhds_unique _ (hl'.comp hk.tendsto_atTop)
  simp only [realPath_jumpProduct] at h
  exact h

end LevyIntegration.Noise
