module

public import LevyIntegration.DaniellCalculus.Signed

@[expose] public section

/-! # Recovering a Daniell integral from the stochastic product rule -/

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

theorem IsProcess.congr_field (hx : D.IsProcess H X) (h : D.Regular) (hp : ξ.Predictable G)
    (he : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ x, H ((s,x),ω) = G ((s,x),ω)) :
    D.IsProcess G X := by
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨I,hi,heq⟩ := of_eventually_equal h.continuous h.local_test (hp.upTo t)
    (fun _ => hx.integral t) (by
      filter_upwards [he] with ω hω
      apply Eventually.of_forall
      rintro n ⟨s,x⟩
      simp only [upTo,indicator,mem_ofPred_eq]
      split
      · next h => exact (hω _ h.1 x).symm
      rfl)
  exact hi.2.congr (heq.mono fun _ hw => hw.exists.choose_spec)

theorem IsProcess.integral_of_sums (hx : D.IsProcess H X) (h : D.Regular)
    (ha : Adapted ξ.F Y) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T)
    (hl : ∀ᵐ ω ∂P, Tendsto (cells T (fun l r =>
      realPath Y ω l * (realPath X ω r - realPath X ω l))) atTop (𝓝 (I ω))) :
    D.Extension (upTo T.toNNReal (lag d Y * H)) I := by
  obtain ⟨_,hi,ht⟩ := h.laws.scalar_sums hx.predictable hx.integral ha hc hT
  obtain ⟨_,hk,hk'⟩ := ht.exists_seq_tendsto_ae
  apply hi.2.congr
  filter_upwards [hk',hl] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ (h₂.comp hk.tendsto_atTop)

def expField (H : Field d Ω) (X : ℝ≥0 → Ω → ℝ) :=
  gradientField (fun _ : Unit => X) direct (fun _ => H)

theorem IsProcess.exp_driver (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hb : Ito.Bracket.Represents B P (vectorPath (fun _ : Unit => X))) :
    ∃ R, D.IsProcess (expField H X) R ∧
      ∀ᵐ ω ∂P, Decomposition (growth (realPath X ω)) (realPath R ω)
        (discountRate (B ω)) (residual (realPath X ω)) (B ω).clock := by
  obtain ⟨R,hR,hc⟩ := h.gradient (fun _ : Unit => hx) (fun _ => hr)
    (direct_smooth.of_le (by norm_num))
  have he := h.ito_process (fun _ : Unit => hx) (fun _ => hr) hb direct_smooth hR
    (ae_of_all _ fun ω => (hc ω).isRightContinuous)
  refine ⟨R,hR,?_⟩
  filter_upwards [he,hx.cadlag h hr,hR.initial] with ω hi hu h₀
  have hv := vectorPath_cadlag (V := fun _ : Unit => X) (ω := ω) (fun _ => hu)
  exact direct_decomposition hv (by simp [realPath,show R 0 ω = 0 from h₀])
    (fun t ht => (hi t ht).2)

theorem IsProcess.exp_sums (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω))
    (hb : Ito.Bracket.Represents B P (vectorPath (fun _ : Unit => X))) :
    D.IsProcess (lag d (multiplier B X) * expField H X)
      (fun t ω => doleansDade B X t ω - 1) := by
  obtain ⟨R,hR,hj⟩ := hx.exp_driver h hr hb
  have ha := hx.multiplier_adapted h hr hb
  have hc := hx.multiplier_cadlag h hr B
  refine ⟨(lag_predictable ha).mul hR.predictable,fun t => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · rw [← ht,upTo_initial]
    apply D.extension_zero.congr
    filter_upwards [hx.initial] with ω hω
    simp [doleansDade,signedExponential,jumpProduct,Ito.Bracket.process,show X 0 ω = 0 from hω]
  suffices hh : D.Extension
      (upTo (t:ℝ).toNNReal (lag d (multiplier B X) * expField H X))
      (fun ω => doleansDade B X t ω - 1) by
    rwa [Real.toNNReal_coe] at hh
  apply hR.integral_of_sums h ha hc (show 0 < (t:ℝ) from ht)
  filter_upwards [hx.cadlag h hr,hx.initial,hx.squareJumps h hr,hj] with ω hu h₀ hs hd
  let _ := (B ω).atomless
  have hl := forward_rule (realPath_cadlag hu) (by simp [realPath,show X 0 ω = 0 from h₀])
    (discountRate_local (B ω)) hs hd (show 0 < (t:ℝ) from ht)
  have he : doleansDade B X t ω = realPath (multiplier B X) ω t *
      growth (realPath X ω) t := by
    simp [doleansDade,signedExponential,multiplier,realPath,growth]
  rw [he,multiplier_eq]
  exact hl

end SimpleRule
end LevyIntegration.Noise
