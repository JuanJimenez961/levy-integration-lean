module

public import LevyIntegration.StochasticExponential.White

@[expose] public section

/-! # The Gaussian exponential solves its stochastic integral equation -/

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

private theorem exp_driver (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    ∃ R, W.IsProcess (gradientField (fun _ : Unit => X) direct (fun _ => H)) R ∧
      ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
        (fun s => -(density H H ω s / 2)) (residual (realPath X ω)) := by
  obtain ⟨R,hR,_,_,h⟩ := exists_ito_process (V := fun _ : Unit => X)
    (F := fun _ => H) (fun _ => hx) (fun _ => hr) direct_smooth
  refine ⟨R,hR,?_⟩
  filter_upwards [h,vectorPath_continuous (ι := Unit) (fun _ => hx) (fun _ => hr),
    hR.zero] with ω hi hc h₀
  have h₀' : R 0 ω = 0 := h₀
  exact direct_decomposition hc.isCadlag (by simp [realPath,h₀'])
    (fun t ht => continuous_change hc (hi t ht).2)

/-- Arbitrary predictable integrands with pathwise locally finite energy. -/
theorem IsProcess.exponential_equation (hx : W.IsProcess H X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) :
    W.SolvesExponential H (exponential H X) := by
  have hk := discount_adapted hx.predictable
  have hc := hx.discount_continuous
  have hu := hx.continuous hr
  have ha : Adapted ξ.F (exponential H X) := fun t => (hk t).mul (hx.adapted t).exp
  have hy : ∀ᵐ ω ∂P, Continuous (fun t => exponential H X t ω) := by
    filter_upwards [hc,hu] with ω hk' hu'
    exact hk'.mul hu'.rexp
  obtain ⟨R,hR,hj⟩ := exp_driver hx hr
  refine ⟨⟨(lag_predictable ha).mul hx.predictable,fun t => ?_⟩,
    hy.mono fun _ h => h.isRightContinuous⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,upTo_initial]
    apply W.integral_zero.localIntegral.congr
    filter_upwards [hx.zero] with ω hω
    have hbr : bracket H H 0 ω = 0 := by simp [bracket,upTo_initial]
    simp [exponential_eq,hbr,show X 0 ω = 0 from hω]
  have ht' : 0 < (t:ℝ) := ht
  obtain ⟨I,hi,htI⟩ := hR.weight hk (hc.mono fun _ h => h.isCadlag) ht'
  obtain ⟨J,hJ,_⟩ := hx.weight ha (hy.mono fun _ h => h.isCadlag) ht'
  have he := hJ.congr_ae hi (upTo_congr_path (by
    filter_upwards [hc,hu] with ω hk' hu'
    exact fun _ hs x => (lag_exp hk'.isCadlag hu'.isCadlag H hs x).symm) _)
  rw [Real.toNNReal_coe] at hJ
  refine hJ.congr (he.trans ?_)
  obtain ⟨k,hk',hl⟩ := htI.exists_seq_tendsto_ae
  filter_upwards [hl,hj,hu,hx.zero,hx.discount_rule] with ω h h' hu' h₀ hd
  have hw : Continuous (realPath X ω) := hu'.comp continuous_real_toNNReal
  obtain ⟨hs,hp⟩ := no_factors hw
  have hl' := forward_rule hw.isCadlag (by simp [realPath,show X 0 ω = 0 from h₀])
    hd.1 hs h' ht'
  simp only [hp,one_mul,← hd.2] at hl'
  have he' : exponential H X t ω = realPath (discount H) ω t * growth (realPath X ω) t := by
    simp [exponential,realPath,growth]
  rw [he']
  exact tendsto_nhds_unique h (hl'.comp hk'.tendsto_atTop)

end GaussianWhite
end LevyIntegration.Noise
