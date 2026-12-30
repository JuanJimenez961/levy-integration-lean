module

public import LevyIntegration.Ito.CovariationMatrix

@[expose] public section

/-! # Multidimensional change of variables with continuous covariation and jumps

The pathwise result obtains the limit of the linear sums from quadratic
variation alone. The probabilistic version identifies that limit with
any stochastic integral obtained as a limit in probability of the same
left sums. Both versions retain the full nonlinear correction at jumps.
-/

open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ}
    {X : ℝ → ι → ℝ} {C : ContinuousBracket ι T} {f : (ι → ℝ) → ℝ}

/-- The linear left sums for a differentiable test. -/
def gradientSums (T : ℝ) (X : ℝ → ι → ℝ) (f : (ι → ℝ) → ℝ) :=
  gridSum T X (fun x y => fderiv ℝ f x (y - x))

omit [DecidableEq ι] in
private theorem taylor_telescope (X : ℝ → ι → ℝ) (f : (ι → ℝ) → ℝ) (T : ℝ) (n : ℕ) :
    gradientSums T X f n = f (X T) - f (X 0) -
      gridSum T X (bilinearStep (hessian f)) n / 2 - gridSum T X (secondError f) n := by
  have ht := Finset.sum_range_sub (fun k => f (X (itoNode T n k))) (n+1)
  rw [itoNode_last,itoNode_zero] at ht
  rw [← ht]
  unfold gradientSums gridSum cellValue
  rw [Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold secondError nonlinear bilinearStep
  ring

theorem EnergyAlong.ito_limit {k : ℕ → ℕ} (h : EnergyAlong T X k) (hk : StrictMono k)
    (hT : 0 < T) (hc : IsCadlag X) (hf : ContDiff ℝ 2 f)
    (hlim : ∀ i j : ι,
      let w := fun x => hessian f x (Pi.single i 1) (Pi.single j 1)
      Tendsto (gridSum T X (coordinateProduct i j w) ∘ k) atTop
        (𝓝 (C.weighted X i j w + ∑' s, jumpValue T X (coordinateProduct i j w) s))) :
    Summable (jumpValue T X (nonlinear f)) ∧
    Tendsto (gradientSums T X f ∘ k) atTop (𝓝 (f (X T) - f (X 0) -
      C.contract X (hessian f) / 2 - ∑' s, jumpValue T X (nonlinear f) s)) := by
  obtain ⟨hs,hq⟩ := h.bilinear_limit hk hT hc (continuous_hessian hf) hlim
  have hj := h.summable_jumps hk hT hc
    (continuous_secondError hf) (secondError_growth hf)
  have he := h.secondError_limit hk hT hc hf
  have hsum : HasSum (jumpValue T X (nonlinear f))
      ((∑' s, jumpValue T X (secondError f) s) +
       (∑' s, jumpValue T X (bilinearStep (hessian f)) s) / 2) := by
    apply (hj.hasSum.add (hs.hasSum.div_const 2)).congr_fun
    intro s
    simp only [jumpValue,secondError,bilinearStep,sub_add_cancel]
  refine ⟨hsum.summable,?_⟩
  rw [hsum.tsum_eq]
  have ht := ((tendsto_const_nhds (x := f (X T) - f (X 0))).sub (hq.div_const 2)).sub he
  rw [show f (X T) - f (X 0) - C.contract X (hessian f) / 2 -
      ((∑' s, jumpValue T X (secondError f) s) + (∑' s, jumpValue T X (bilinearStep (hessian f)) s) / 2) =
      f (X T) - f (X 0) - (C.contract X (hessian f) +
        ∑' s, jumpValue T X (bilinearStep (hessian f)) s) / 2 -
        ∑' s, jumpValue T X (secondError f) s by ring]
  exact ht.congr (fun n => (taylor_telescope X f T (k n)).symm)

/-- Pathwise Itô formula on the fixed horizon. No convergence assumption
on the linear sums or summability assumption on the jumps is required. -/
theorem HasCovariation.ito_limit (h : HasCovariation X C) (hf : ContDiff ℝ 2 f) :
    Summable (jumpValue T X (nonlinear f)) ∧
    Tendsto (gradientSums T X f) atTop (𝓝 (f (X T) - f (X 0) -
      C.contract X (hessian f) / 2 - ∑' s, jumpValue T X (nonlinear f) s)) :=
  EnergyAlong.ito_limit (k := id) h.bounded_energy strictMono_id h.positive h.cadlag hf
    (fun i j => h.quadratic_limit i j _
      (((continuous_hessian hf).clm_apply continuous_const).clm_apply continuous_const))

/-- The Jacod–Shiryaev correction with both continuous covariation and
jumps. The continuous term contracts the *entire* Hessian matrix. -/
theorem HasCovariation.ito (h : HasCovariation X C) (hf : ContDiff ℝ 2 f)
    {I : ℝ} (hi : Tendsto (gradientSums T X f) atTop (𝓝 I)) :
    HasSum (fun s : Ioc 0 T => f (X s) - f (leftLim X s) -
      fderiv ℝ f (leftLim X s) (X s - leftLim X s))
      (f (X T) - f (X 0) - I - C.contract X (hessian f) / 2) := by
  obtain ⟨hs,ht⟩ := h.ito_limit hf
  rw [tendsto_nhds_unique hi ht]
  convert hs.hasSum using 1
  · rfl
  · ring

/-- Identification with a stochastic integral known as a probability
limit. A single almost sure bracket criterion suffices at this horizon. -/
theorem ito_in_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ → ι → ℝ} {B : Ω → ContinuousBracket ι T}
    (h : ∀ᵐ ω ∂P, HasCovariation (Y ω) (B ω)) (hf : ContDiff ℝ 2 f)
    {I : Ω → ℝ} (hi : TendstoInMeasure P (fun n ω => gradientSums T (Y ω) f n) atTop I) :
    ∀ᵐ ω ∂P, HasSum (fun s : Ioc 0 T => f (Y ω s) - f (leftLim (Y ω) s) -
      fderiv ℝ f (leftLim (Y ω) s) (Y ω s - leftLim (Y ω) s))
      (f (Y ω T) - f (Y ω 0) - I ω - (B ω).contract (Y ω) (hessian f) / 2) := by
  obtain ⟨k,hk,hl⟩ := hi.exists_seq_tendsto_ae
  filter_upwards [h,hl] with ω hc hi'
  apply hc.ito hf
  have ht := (hc.ito_limit hf).2
  rwa [tendsto_nhds_unique hi' (ht.comp hk.tendsto_atTop)]

end LevyIntegration.Ito
