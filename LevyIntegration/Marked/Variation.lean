module

public import LevyIntegration.Marked.Cutoff

@[expose] public section

/-! # Quadratic variation in the presence of an arbitrary continuous summand -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}
variable {R S U : MarkField d Ω} {I J : Ω → ℝ} {w : ℝ → ℝ≥0∞}
    {t : ℝ≥0} {n : ℕ} {ω : Ω} {A : Set (ST d × Ω)}
variable {Z : ℝ≥0 → Ω → ℝ} {B : Ω → ℝ → ℝ}

private theorem approx_grid (hr : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ξ.markMass cutSquare R ω ∂P) ≠ ∞) (hT : 0 < T)
    (hz : GridVariation P T (realPath Z) B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hm : ∀ t, AEMeasurable (Z t) P) (hb : ∀ t, AEMeasurable (fun ω => B ω t) P)
    (j : ℕ) :
    GridVariation P T (realPath (Z+ξ.jumpApprox R j)) (B + ξ.markVariation (retain R j)) := by
  let _ := ξ.isProbability
  have hu := (ae_lt_top (hr.markMass cutSquare_meas) hf).mono fun _ h => h.ne
  have hs : ξ.LocalMarkCondition R := fun t => hu.mono fun ω h =>
    ne_top_of_le_ne_top h (ξ.markMass_upTo_le R cutSquare_zero ω t)
  have ha := (hr.large_adapted hs).add (hr.clipped.cutoff_martingale
    (RealPredictable.clipped_second ξ R hf) j).stronglyAdapted.adapted
  have hq := (hr.sample_square hu).mono fun ω h => retained_square (hr.path ω) h j
  refine gridVariation_of_subseq (fun _ => (hm _).add ha.measurable.aemeasurable)
    (fun t => (hb t).add ((hr.truncate j).variation_measurable hq t)) ?_
  intro k hk
  obtain ⟨l,hl,he⟩ := hz.extract hk
  refine ⟨l,hl,?_⟩
  filter_upwards [hr.approx_prefix hf j hT,hc,he] with ω hω hcont ht
  exact hω (realPath Z ω) (B ω) _ (hk.comp hl)
    (hcont.comp continuous_real_toNNReal).continuousOn ht

theorem RealPredictable.grid_with_compensated (hr : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ξ.markMass cutSquare R ω ∂P) ≠ ∞)
    (hx : ∀ t, ξ.CompensatedL2 (Noise.markUpTo t (Noise.clipped R)) (X t))
    (ha : Adapted ξ.F X) (hT : 0 < T)
    (hz : GridVariation P T (realPath Z) B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hm : ∀ t, AEMeasurable (Z t) P) (hb : ∀ t, AEMeasurable (fun ω => B ω t) P) :
    GridVariation P T (realPath (Z+(ξ.largeProcess R + X))) (B + ξ.markVariation R) := by
  let _ := ξ.isProbability
  have hu := (ae_lt_top (hr.markMass cutSquare_meas) hf).mono fun _ h => h.ne
  have hs : ξ.LocalMarkCondition R := fun t => hu.mono fun ω h =>
    ne_top_of_le_ne_top h (ξ.markMass_upTo_le R cutSquare_zero ω t)
  have had := (hr.large_adapted hs).add ha
  refine gridVariation_of_approximation hT (fun _ => (hm _).add had.measurable.aemeasurable)
    (fun t => (hb t).add (hr.variation_measurable (hr.sample_square hu) t))
    (approx_grid hr hf hT hz hc hm hb) ?_ ?_
  · filter_upwards [hr.variation_uniform hu T] with ω h
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with j hj
    intro t ht
    simpa only [Pi.add_apply,dist_add_left] using hj t ht
  intro k _
  have h2 := clipped_second ξ R hf
  have he := hr.clipped.qsum_cutoff_error h2 hx (hr.clipped.marked_martingale h2 hx ha) hT k
  refine he.congr_left fun j => ae_of_all _ fun ω => ?_
  have h (j) : realPath (Z+(ξ.largeProcess R + X)) ω - realPath (Z+ξ.jumpApprox R j) ω =
      realPath (X - ξ.markCutoff (Noise.clipped R) j) ω := by
    funext t
    simp only [realPath,Pi.sub_apply,Pi.add_apply,jumpApprox]
    abel
  exact congrArg (fun f => qsum T f (k j) (k j+1)) (h j).symm

end LevyIntegration.Noise
