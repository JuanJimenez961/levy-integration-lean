module

public import LevyIntegration.Ito.Nodes
public import LevyIntegration.Ito.Probability

@[expose] public section

/-! # Multivariate Itô formula from unweighted covariation in probability

The only convergence hypothesis is on raw products of coordinate increments.
It is uniform over pairs of grid nodes in probability. Both the left sums
of the gradient and the Hessian weights follow from this hypothesis.
-/

open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} [Fintype ι]
    {Y : Ω → ℝ → ι → ℝ} {B : Ω → ContinuousBracket ι T} {f : (ι → ℝ) → ℝ}

/-- Convergence of the largest grid interval error in probability. -/
structure RawCovariationInMeasure (P : Measure Ω) (Y : Ω → ℝ → ι → ℝ)
    (B : Ω → ContinuousBracket ι T) : Prop where
  positive : 0 < T
  measurable : ∀ t, Measurable (fun ω => Y ω t)
  cadlag : ∀ᵐ ω ∂P, IsCadlag (Y ω)
  limit : TendstoInMeasure P (fun n ω => bracketError T (Y ω) (B ω) n) atTop (fun _ => 0)

theorem RawCovariationInMeasure.extract (h : RawCovariationInMeasure P Y B)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, HasRawCovariationAlong (Y ω) (B ω) (k ∘ l) := by
  obtain ⟨l,hl,he⟩ := (h.limit.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  filter_upwards [h.cadlag,he] with ω hc hω
  exact rawAlong_of_bracketError h.positive hc (hk.comp hl) hω

theorem RawCovariationInMeasure.weighted [IsFiniteMeasure P]
    (h : RawCovariationInMeasure P Y B) : CovariationInMeasure P Y B := by
  refine ⟨h.positive,h.cadlag,?_,?_⟩
  · obtain ⟨k,hk,he⟩ := h.extract strictMono_id
    intro i j w hw
    exact he.mono fun _ hω => (hω.weighted (strictMono_id.comp hk) i j w hw).1
  intro i j w hw
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ω => gridSum T (Y ω) (coordinateProduct i j w) n) P := by
    apply Measurable.aestronglyMeasurable
    have hd : Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
        coordinateProduct i j w p.1 p.2) := by
      unfold coordinateProduct
      fun_prop
    unfold gridSum cellValue
    refine Finset.measurable_fun_sum _ fun r _ => ?_
    exact hd.measurable.comp ((h.measurable (itoNode T n r)).prodMk
      (h.measurable (itoNode T n (r+1))))
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro k hk
  obtain ⟨l,hl,he⟩ := h.extract hk
  exact ⟨l,hl,he.mono fun _ hω => (hω.weighted (hk.comp hl) i j w hw).2⟩

/-- The gradient integral is constructed in probability. The jump series
is summable and gives the Jacod–Shiryaev identity at the fixed horizon. -/
theorem RawCovariationInMeasure.ito [IsFiniteMeasure P] [DecidableEq ι]
    (h : RawCovariationInMeasure P Y B) (hf : ContDiff ℝ 2 f) :
    ∃ I : Ω → ℝ, TendstoInMeasure P (fun n ω => gradientSums T (Y ω) f n) atTop I ∧
      ∀ᵐ ω ∂P, HasSum (fun s : Ioc 0 T => f (Y ω s) - f (leftLim (Y ω) s) -
        fderiv ℝ f (leftLim (Y ω) s) (Y ω s - leftLim (Y ω) s))
        (f (Y ω T) - f (Y ω 0) - I ω - (B ω).contract (Y ω) (hessian f) / 2) :=
  h.weighted.exists_ito h.measurable hf

end LevyIntegration.Ito
