module

public import LevyIntegration.DaniellCalculus.NodeLimits
public import LevyIntegration.DaniellCalculus.Variation
public import Mathlib.MeasureTheory.Measure.Stieltjes

@[expose] public section

/-! # A single increasing quadratic variation with the correct jumps -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}
variable {x a : ℝ → ℝ} {s t : ℝ} {k : ℕ → ℕ}

/-- A total quadratic variation and the jump identity needed to split
its Stieltjes measure. Grid convergence is stated separately. -/
structure SquareClock (x a : ℝ → ℝ) : Prop where
  path : IsCadlag x
  clock : IsCadlag a
  initial : ∀ s ≤ 0, a s = 0
  monotone : Monotone a
  jump : ∀ s, 0 < s → a s - leftLim a s = (x s - leftLim x s)^2

theorem squareClock_of_prefix (hx : IsCadlag x) (ha : IsCadlag a) (h0 : ∀ s ≤ 0, a s = 0)
    (hp : ∀ n : ℕ, 0 < n → ∃ k, PrefixLimit n x a k) : SquareClock x a := by
  refine ⟨hx,ha,h0,?_,?_⟩
  · intro s t hst
    rcases le_total t 0 with ht|ht
    · rw [h0 _ (hst.trans ht),h0 _ ht]
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨_,h⟩ := hp n (by exact_mod_cast ht.trans_lt hn)
    rcases le_total 0 s with hs|hs
    · exact h.monotone ⟨hs,hst.trans hn.le⟩ ⟨ht,hn.le⟩ hst
    rw [h0 s hs,← h0 0 le_rfl]
    exact h.monotone ⟨le_rfl,ht.trans hn.le⟩ ⟨ht,hn.le⟩ ht
  · intro s hs
    obtain ⟨n,hn⟩ := exists_nat_gt s
    obtain ⟨_,h⟩ := hp n (by exact_mod_cast hs.trans hn)
    exact h.jump ⟨hs,hn.le⟩

theorem squareClock_ae {X A : Ω → ℝ → ℝ} (hx : ∀ᵐ ω ∂P, IsCadlag (X ω))
    (ha : ∀ᵐ ω ∂P, IsCadlag (A ω)) (h0 : ∀ᵐ ω ∂P, ∀ s ≤ 0, A ω s = 0)
    (h : ∀ T, 0 < T → GridVariation P T X A) : ∀ᵐ ω ∂P, SquareClock (X ω) (A ω) := by
  have hp (n : ℕ) : ∀ᵐ ω ∂P, 0 < n → ∃ k, PrefixLimit n (X ω) (A ω) k := by
    by_cases hn : 0 < n
    · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      obtain ⟨k,hk,hl⟩ := (h n hn').extract strictMono_id
      filter_upwards [hx,ha,hl] with ω hu hv hw
      exact fun _ => ⟨k,hn',hu,hv,hk,hw⟩
    exact ae_of_all _ fun _ h' => (hn h').elim
  filter_upwards [hx,ha,h0,ae_all_iff.mpr hp] with ω hu hv hw hh
  exact squareClock_of_prefix hu hv hw hh

def SquareClock.stieltjes (h : SquareClock x a) : StieltjesFunction ℝ where
  toFun := a
  mono' := h.monotone
  right_continuous' t := continuousWithinAt_Ioi_iff_Ici.mp (h.clock.isRightContinuous t)

end LevyIntegration.Ito

namespace LevyIntegration.Noise.SimpleRule
open LevyIntegration.Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : Field d Ω} {D : ξ.SimpleRule} {X Z : ℝ≥0 → Ω → ℝ}

theorem IsProcess.squareClock (hx : D.IsProcess H X) (h : D.Regular)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (hz : D.IsProcess (lag d X * H) Z)
    (hs : ∀ᵐ ω ∂P, IsRightContinuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, SquareClock (realPath X ω) (quadraticPath X Z ω) := by
  have hc := hx.cadlag h hr
  refine squareClock_ae (hc.mono fun _ hω => realPath_cadlag hω) ?_ ?_
    (fun _ hT => hx.gridVariation h hr hz hs hT)
  · filter_upwards [hc,hz.cadlag h hs] with ω hu hv using quadraticPath_cadlag hu hv
  filter_upwards [hz.initial] with ω h0
  intro s hs
  have h' : Z 0 ω = 0 := h0
  simp [quadraticPath,realPath,Real.toNNReal_of_nonpos hs,h']

end LevyIntegration.Noise.SimpleRule
