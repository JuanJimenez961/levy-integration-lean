module

public import LevyIntegration.StochasticExponential.Weights

@[expose] public section

/-! # Left limits as simultaneous weights on the two integrands -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
open Exponential
variable {W : ξ.GaussianWhite} {H' G' : Field d Ω}

namespace GaussianWhite

theorem PairProcess.congr_fields (hx : W.PairProcess H G X)
    (hp : ξ.Predictable H') (hg : ξ.Predictable G')
    (he : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ∀ x,
      H ((s,x),ω) = H' ((s,x),ω) ∧ G ((s,x),ω) = G' ((s,x),ω)) :
    W.PairProcess H' G' X := by
  refine ⟨hp,hg,fun t => (hx.value t).replace (hp.upTo t) (hg.upTo t)
    (upTo_congr_path ?_ t) (upTo_congr_path ?_ t)⟩
  · exact he.mono fun _ h s hs x => (h s hs x).1
  exact he.mono fun _ h s hs x => (h s hs x).2

theorem PairProcess.weight (hx : W.PairProcess H G X) (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) :
    ∃ I, W.PairIntegral (upTo T.toNNReal (lag d Y * H)) (upTo T.toNNReal (lag d Y * G)) I ∧
      TendstoInMeasure P (fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n) atTop I := by
  obtain ⟨I,hi,ht⟩ := hx.firstOrder (V := fun _ : Unit => Y)
    (fun _ => ha) (hc.mono fun _ h _ => h) (continuous_apply ()) hT
  refine ⟨I,hi,?_⟩
  have he : weightedSums T (fun _ : Unit => Y) (fun v => v ()) X =
      fun n ω => cells T (fun l r =>
        realPath Y ω l * (realPath X ω r - realPath X ω l)) n := by
    funext n ω
    simp only [weightedSums,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,cells]
    rfl
  rw [he] at ht
  exact ht

theorem PairProcess.integral_of_sums (hx : W.PairProcess H G X) (ha : Adapted ξ.F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (hT : 0 < T) {Z : Ω → ℝ}
    (hl : ∀ᵐ ω ∂P, Tendsto (cells T (fun l r =>
      realPath Y ω l * (realPath X ω r - realPath X ω l))) atTop (𝓝 (Z ω))) :
    W.PairIntegral (upTo T.toNNReal (lag d Y * H)) (upTo T.toNNReal (lag d Y * G)) Z := by
  obtain ⟨_,hi,ht⟩ := hx.weight ha hc hT
  obtain ⟨_,hk,hk'⟩ := ht.exists_seq_tendsto_ae
  apply hi.congr
  filter_upwards [hk',hl] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ (h₂.comp hk.tendsto_atTop)

end GaussianWhite
end LevyIntegration.Noise
