module

public import LevyIntegration.StochasticExponential.Process

@[expose] public section

/-! # Scalar predictable weights and their left-endpoint sums -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential

/-- A predictable representative of the left limit of a process. -/
def lag (d : ℕ) (Y : ℝ≥0 → Ω → ℝ) : Field d Ω :=
  leftWeight d (fun _ : Unit => Y) (fun v => v ())

theorem lag_predictable (ha : Adapted ξ.F Y) : ξ.Predictable (lag d Y) :=
  leftWeight_predictable (fun _ : Unit => ha) (continuous_apply ())

omit m in
theorem lag_eval {ω : Ω} (hy : IsCadlag (fun t => Y t ω)) {s : ℝ} (hs : 0 < s)
    (x : Space d) : lag d Y ((s,x),ω) = leftLim (realPath Y ω) s := by
  rw [realPath_left hy hs,← leftEval_eq_leftLim hy (Real.toNNReal_pos.mpr hs)]
  rfl

theorem upTo_congr_path (he : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ x,
    H ((s,x),ω) = G ((s,x),ω)) (t : ℝ≥0) :
    upTo t H =ᵐ[(base d).prod P] upTo t G := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with z hz
  rcases z with ⟨⟨s,x⟩,ω⟩
  simp only [upTo,indicator,mem_ofPred_eq]
  split
  · next h => exact hz s h.1 x
  rfl

theorem IntegralLaws.scalar_sums {R : Field d Ω → (Ω → ℝ) → Prop}
    (L : ξ.IntegralLaws R) (hp : ξ.Predictable H) (hv : ∀ t, R (upTo t H) (X t))
    (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) :
    ∃ I, R (upTo T.toNNReal (lag d Y * H)) I ∧
      TendstoInMeasure P (fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n) atTop I := by
  obtain ⟨I,hi,ht⟩ := L.firstOrder hp hv
    (V := fun _ : Unit => Y) (fun _ => ha)
    (hc.mono fun _ h _ => h) (continuous_apply ()) hT
  refine ⟨I,hi,?_⟩
  have he : weightedSums T (fun _ : Unit => Y) (fun v => v ()) X =
      fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n := by
    funext n ω
    simp only [weightedSums,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,cells]
    rfl
  rw [he] at ht
  exact ht

omit m in
theorem lag_exp {K : ℝ≥0 → Ω → ℝ} {ω : Ω} (hk : IsCadlag (fun t => K t ω))
    (hu : IsCadlag (fun t => X t ω)) (H : Field d Ω) {s : ℝ} (hs : 0 < s) (x : Space d) :
    (lag d K * gradientField (fun _ : Unit => X) direct (fun _ => H)) ((s,x),ω) =
      (lag d (fun t ω => K t ω * Real.exp (X t ω)) * H) ((s,x),ω) := by
  have hv : IsCadlag (fun t => K t ω * Real.exp (X t ω)) :=
    hk.mul (hu.continuous_comp Real.continuous_exp)
  have hl : leftLim (realPath (fun t ω => K t ω * Real.exp (X t ω)) ω) s =
      leftLim (realPath K ω) s * Real.exp (leftLim (realPath X ω) s) :=
    leftLim_eq_of_tendsto (((realPath_cadlag hk).tendsto_nhdsLT_leftLim s).mul
      ((Real.continuous_exp.tendsto _).comp ((realPath_cadlag hu).tendsto_nhdsLT_leftLim s)))
  simp only [Pi.mul_apply,lag_eval hk hs,lag_eval (Y := fun t ω => K t ω * Real.exp (X t ω)) hv hs,hl,gradientField,
    direct_derivative,leftEval_eq_leftLim hu (Real.toNNReal_pos.mpr hs),realPath_left hu hs,
    mul_assoc]

namespace MixedBasis
open GaussianWhite

variable {B : ξ.MixedBasis}

theorem IsProcess.weight (hx : B.IsProcess H X) (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) :
    ∃ I, B.IsIntegral (upTo T.toNNReal (lag d Y * H)) I ∧
      TendstoInMeasure P (fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n) atTop I :=
  B.laws.scalar_sums hx.predictable hx.value ha hc hT

theorem IsProcess.integral_of_sums (hx : B.IsProcess H X) (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) {Z : Ω → ℝ}
    (hl : ∀ᵐ ω ∂P, Tendsto (cells T (fun l r =>
      realPath Y ω l * (realPath X ω r - realPath X ω l))) atTop (𝓝 (Z ω))) :
    B.IsIntegral (upTo T.toNNReal (lag d Y * H)) Z := by
  obtain ⟨_,hi,ht⟩ := hx.weight ha hc hT
  obtain ⟨_,hk,hk'⟩ := ht.exists_seq_tendsto_ae
  apply hi.congr
  filter_upwards [hk',hl] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ (h₂.comp hk.tendsto_atTop)

theorem IsProcess.congr_field (hx : B.IsProcess H X) (hp : ξ.Predictable G)
    (ha : B.LocallyAdmissible G)
    (he : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ x, H ((s,x),ω) = G ((s,x),ω)) :
    B.IsProcess G X := by
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨_,hi⟩ := B.exists_integral (hp.upTo t) (ha t)
  exact hi.congr (hi.congr_ae (hx.value t) (upTo_congr_path he t).symm)

theorem IsProcess.weight_local (hx : B.IsProcess H X) (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) : B.LocallyAdmissible (lag d Y * H) := by
  intro t
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,upTo_initial]
    exact B.integral_zero.admissible
  obtain ⟨_,hi,_⟩ := hx.weight ha hc (show 0 < (t:ℝ) from ht)
  rw [Real.toNNReal_coe] at hi
  exact hi.admissible

end MixedBasis
end LevyIntegration.Noise
