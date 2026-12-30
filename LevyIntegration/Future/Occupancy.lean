module

public import LevyIntegration.Future.Extension
public import LevyIntegration.Quadratic.Atomic

@[expose] public section

/-! # Recovering counts by observing empty time cells

For an integer count k, its excess over the occupied-cell indicator is at
most k² - k. Simplicity in time makes the sum of the latter errors vanish
under mesh refinement by the atomic quadratic variation formula.
-/

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {s t l r : ℝ≥0} {D : Set (Mark d)} {A : Set Ω}
open Ito

namespace VoidWindow

variable {T : ℝ}

def cell (D : Set (Mark d)) (T : ℝ) (n i : ℕ) :=
  D ∩ markTime ⁻¹' Ioc (itoNode T n i) (itoNode T n (i+1))

theorem subwindow (hd : ξ.VoidWindow s D) (T : ℝ) (n i : ℕ) :
    ξ.VoidWindow s (cell D T n i) := by
  obtain ⟨hm,hf,hs,t,ht,hb⟩ := hd
  exact ⟨hm.inter (measurable_markTime measurableSet_Ioc),
    ne_top_of_le_ne_top hf (measure_mono inter_subset_left),
    fun _ h => hs _ h.1,t,ht,fun _ h => hb _ h.1⟩

open Classical in
def occupied (μ : Measure (Mark d)) (E : Set (Mark d)) : ℝ :=
  if μ E = 0 then 0 else 1

private theorem error {μ : Measure (Mark d)} {E : Set (Mark d)} (h : ∃ k : ℕ, μ E = k) :
    ‖occupied μ E - μ.real E‖ ≤ μ.real E ^ 2 - μ.real E := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => simp [occupied,measureReal_def,hk]
  | succ k =>
    have hp : 0 < (k:ℝ≥0∞)+1 := by positivity
    simp [occupied,measureReal_def,hk,hp.ne',ENNReal.toReal_add,
      show (k:ℝ≥0∞) ≠ ∞ by finiteness]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem occupancy_limit {μ : Measure (Mark d)} (hs : SimpleSample μ)
    (hm : MeasurableSet D) (hf : μ D ≠ ∞) (hT : 0 < T) (hb : ∀ z ∈ D, markTime z ∈ Ioc 0 T)
    (hn : ∀ n i, ∃ k : ℕ, μ (cell D T n i) = k) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), occupied μ (cell D T n i)) atTop
      (𝓝 (μ.real D)) := by
  let g := D.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hm
  have hi : Integrable g μ :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have h₂ : (fun a => g a ^ 2) = g := by
    funext a
    by_cases ha : a ∈ D <;> simp [g,ha]
  let X := cumulative markTime μ g
  have hx : X T = μ.real D := by
    unfold X cumulative g
    rw [integral_indicator hm,Measure.restrict_restrict hm,inter_eq_left.mpr (show D ⊆ markTime ⁻¹' Ioc 0 T from hb)]
    simp
  have h₀ : X 0 = 0 := by simp [X,cumulative]
  have hd (n i) : delta T X n i = μ.real (cell D T n i) := by
    unfold X
    rw [cumulative_delta measurable_markTime hi hT]
    unfold g
    rw [integral_indicator hm,Measure.restrict_restrict hm]
    simp [cell]
  have he (n) : (∑ i ∈ Finset.range (n+1), μ.real (cell D T n i)) = μ.real D := by
    simp_rw [← hd]
    unfold delta
    rw [Finset.sum_range_sub (fun i => X (itoNode T n i)),itoNode_last,itoNode_zero,h₀,
      sub_zero,hx]
  have h := prefixError_atomic hs hg hi (by rwa [h₂]) hT
  rw [h₂] at h
  have hl := (prefixError_iff (X := fun _ => X) (A := fun _ => X) (k := id) (T := T)).mp h
    (fun n => n+1) (fun _ => le_rfl)
  simp only [id_eq,itoNode_last,hx] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  rw [← he n,← Finset.sum_sub_distrib,qsum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [hd]
  exact error (hn n i)

theorem measurable_count (hd : ξ.VoidWindow s D) :
    Measurable[ξ.futurePoints s] (fun ω => (ξ.N ω).real D) := by
  obtain ⟨t,ht,hb⟩ := hd.2.2.2
  have hpos : ∀ z ∈ D, 0 < markTime z := fun z hz => s.property.trans_lt (hd.2.2.1 z hz)
  have h (n i) := hd.subwindow t n i
  have hn (n i) := ξ.ae_nat_count (h n i).1 (fun _ hz => hpos _ hz.1) (h n i).2.1
  refine futurePoints_limit (f := fun n ω => ∑ i ∈ Finset.range (n+1),
    occupied (ξ.N ω) (cell D t n i)) ?_ ?_
  · intro n
    have ho (i) : Measurable[ξ.futurePoints s] (fun ω => occupied (ξ.N ω) (cell D t n i)) := by
      exact Measurable.ite (h n i).measurable measurable_const measurable_const
    let : MeasurableSpace Ω := ξ.futurePoints s
    exact Finset.measurable_sum _ fun i _ => ho i
  filter_upwards [ξ.ae_simpleSample,ξ.ae_nat_count hd.1 hpos hd.2.1,
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hn n)] with ω hs hf he
  obtain ⟨k,hk⟩ := hf
  exact occupancy_limit hs hd.1 (hk.trans_ne (ENNReal.natCast_ne_top k))
    (s.property.trans_lt ht) (fun z hz => ⟨hpos z hz,hb z hz⟩) he

end VoidWindow
end LevyIntegration.Noise
