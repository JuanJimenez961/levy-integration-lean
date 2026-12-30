module

public import LevyIntegration.Quadratic.Martingale
public import LevyIntegration.Quadratic.FiniteVariation

@[expose] public section

/-! # Orthogonality from a continuous bracket and vanishing cross sums

For every scalar c, the energy of X + cY dominates the expected quadratic
variation of X when the cross sums vanish. This gives orthogonality when
the latter expectation equals the second moment of X. No uniform bound
on the total variation of Y across samples is needed.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise
open Ito

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G : Field d Ω} {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ}

variable {ℱ : Filtration ℝ≥0 m} {A : Ω → ℝ → ℝ} [IsFiniteMeasure P]

private theorem lower_moment (hT : 0 < T)
    (hm : Martingale (X + Y) ℱ P) (hx : ∀ t, MemLp (X t + Y t) 2 P)
    (hg : GridVariation P T (realPath X) A) (hi : Integrable (fun ω => A ω T) P)
    (hc : ∀ k : ℕ → ℕ, StrictMono k → ∀ᵐ ω ∂P, Tendsto (fun n =>
      crossSum T (realPath X ω) (realPath Y ω) (k n) (k n+1)) atTop (𝓝 0)) :
    (∫ ω, A ω T ∂P) ≤ ∫ ω, (X T.toNNReal ω + Y T.toNNReal ω) ^ 2 ∂P := by
  obtain ⟨k,hk,hl⟩ := hg.exists_seq_tendsto_ae
  let Q (n : ℕ) (ω : Ω) := qsum T (realPath (X+Y) ω) (k n) (k n+1)
  have hQ (n : ℕ) : Integrable (Q n) P := by
    unfold Q qsum
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((hx (itoNode T (k n) (i+1)).toNNReal).sub
      (hx (itoNode T (k n) i).toNNReal)).integrable_sq
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => min (A ω T) (Q n ω)) atTop (𝓝 (A ω T)) := by
    filter_upwards [hl,hc k hk] with ω he h
    have ht : Tendsto (fun n => qsum T (realPath X ω) (k n) (k n+1)) atTop (𝓝 (A ω T)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) _ he
      intro n
      simpa only [itoNode_last] using norm_le_prefixError (realPath X ω) (A ω) (k n)
        (le_refl (k n + 1))
    have hb := (tendsto_const_nhds (x := A ω T)).min (ht.add (h.const_mul 2))
    simp only [mul_zero,add_zero,min_self] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds
      (fun n => min_le_min le_rfl ?_) (fun _ => min_le_left _ _)
    change _ ≤ qsum T (realPath X ω + realPath Y ω) (k n) (k n+1)
    rw [qsum_add]
    exact add_le_add_left (le_add_of_nonneg_right (qsum_nonneg _ _ _ _)) _
  have hu (n) : Integrable (fun ω => min (A ω T) (Q n ω)) P := hi.inf (hQ n)
  have he := tendsto_integral_of_dominated_convergence (fun ω => |A ω T|)
    (fun n => (hu n).aestronglyMeasurable) hi.abs (fun n => by
      filter_upwards with ω
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans (qsum_nonneg _ _ _ _)),
        (min_le_left _ _).trans (le_abs_self _)⟩) hlim
  apply le_of_tendsto he
  filter_upwards with n
  refine (integral_mono (hu n) (hQ n) (fun _ => min_le_right _ _)).trans ?_
  unfold Q
  rw [martingale_qsum hT hm hx]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

omit [IsFiniteMeasure P] in
private theorem square_minimum {U V : Ω → ℝ} (hx : MemLp U 2 P) (hy : MemLp V 2 P)
    (h : ∀ c : ℝ, (∫ ω, U ω ^ 2 ∂P) ≤ ∫ ω, (U ω + c * V ω) ^ 2 ∂P) :
    (∫ ω, U ω * V ω ∂P) = 0 := by
  let a := ∫ ω, V ω ^ 2 ∂P
  let b := ∫ ω, U ω * V ω ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hh (c : ℝ) : 0 ≤ 2 * c * b + c ^ 2 * a := by
    have he (ω) : (U ω + c * V ω) ^ 2 =
        U ω ^ 2 + (2 * c * (U ω * V ω) + c ^ 2 * V ω ^ 2) := by ring
    have h' := h c
    have hi : Integrable (fun ω => 2 * c * (U ω * V ω)) P := (hx.integrable_mul hy).const_mul _
    have hj := hy.integrable_sq.const_mul (c^2)
    simp_rw [he] at h'
    have hc : Integrable (fun ω => 2 * c * (U ω * V ω) + c ^ 2 * V ω ^ 2) P := hi.add hj
    rw [integral_add hx.integrable_sq hc,integral_add hi hj,
      integral_const_mul,integral_const_mul,le_add_iff_nonneg_right] at h'
    exact h'
  have hp : 0 < a + 1 := by positivity
  have h' := hh (-b / (a+1))
  field_simp at h'
  change b = 0
  nlinarith [mul_nonneg (sq_nonneg b) ha,sq_nonneg b]

/-- A continuous martingale with the correct expected bracket is orthogonal
to every square-integrable martingale of samplewise finite variation
starting at zero. Here only variation along the grids is used. -/
theorem orthogonal_gridBV (hT : 0 < T) (hm : Martingale X ℱ P) (hn : Martingale Y ℱ P)
    (hx : ∀ t, MemLp (X t) 2 P) (hy : ∀ t, MemLp (Y t) 2 P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hb : ∀ᵐ ω ∂P, GridBV T (realPath Y ω))
    (hg : GridVariation P T (realPath X) A) (hi : Integrable (fun ω => A ω T) P)
    (he : (∫ ω, A ω T ∂P) = ∫ ω, X T.toNNReal ω ^ 2 ∂P) :
    (∫ ω, X T.toNNReal ω * Y T.toNNReal ω ∂P) = 0 := by
  apply square_minimum (hx _) (hy _)
  intro c
  rw [← he]
  apply lower_moment hT (hm.add (hn.smul c)) (fun t => (hx t).add ((hy t).const_smul c)) hg hi
  intro k hk
  filter_upwards [hc,hb] with ω hω h
  have hl := h.cross_zero hT (show ContinuousOn (realPath X ω) (Icc 0 T) from
    (hω.comp continuous_real_toNNReal).continuousOn) hk (r := fun n => k n + 1) (fun _ => le_rfl)
  simpa only [crossSum,delta,realPath,Pi.smul_apply,smul_eq_mul,← mul_sub,
    mul_left_comm _ c,← Finset.mul_sum,mul_zero] using hl.const_mul c

end LevyIntegration.Noise
