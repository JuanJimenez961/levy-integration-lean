module

public import LevyIntegration.Quadratic.Prefix

@[expose] public section

/-! # Stability of grid variation under small squared increments -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

private theorem qsum_expand (X Y : ℝ → ℝ) (T : ℝ) (n r : ℕ) :
    qsum T X n r - qsum T Y n r =
      2 * (∑ i ∈ Finset.range r, delta T (X-Y) n i * delta T Y n i) +
        qsum T (X-Y) n r := by
  unfold qsum
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [delta,Pi.sub_apply]
  ring

private theorem small_error {k r : ℕ → ℕ} {X Y : ℕ → ℝ → ℝ} {a : ℝ}
    (hr : ∀ j, r j ≤ k j+1)
    (he : Tendsto (fun j => qsum T (X j - Y j) (k j) (k j+1)) atTop (𝓝 0))
    (hb : Tendsto (fun j => qsum T (Y j) (k j) (k j+1)) atTop (𝓝 a)) :
    Tendsto (fun j => qsum T (X j) (k j) (r j) - qsum T (Y j) (k j) (r j))
      atTop (𝓝 0) := by
  let E := fun j => X j - Y j
  have ht : Tendsto (fun j => qsum T (E j) (k j) (r j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => qsum_nonneg _ _ _ _) (fun j => qsum_mono _ _ _ (hr j)) he
  let Z := fun j => ∑ i ∈ Finset.range (r j), delta T (E j) (k j) i * delta T (Y j) (k j) i
  have hsq : Tendsto (fun j => Z j ^ 2) atTop (𝓝 0) := by
    have hl := ht.mul hb
    rw [zero_mul] at hl
    refine squeeze_zero (fun _ => sq_nonneg _) (fun j => ?_) hl
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (qsum_mono _ _ _ (hr j)) (qsum_nonneg _ _ _ _))
  have hz : Tendsto Z atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => le_rfl) ?_
    simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hsq.sqrt
  simpa only [qsum_expand,mul_zero,add_zero] using (hz.const_mul 2).add ht

variable {X A : Ω → ℝ → ℝ}

theorem GridVariation.extract (h : GridVariation P T X A)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P,
      Tendsto (fun j => prefixError T (X ω) (A ω) (k (l j))) atTop (𝓝 0) :=
  (TendstoInMeasure.comp h hk.tendsto_atTop).exists_seq_tendsto_ae

theorem gridVariation_of_subseq [IsFiniteMeasure P]
    (hx : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (ha : ∀ t, AEMeasurable (fun ω => A ω t) P)
    (h : ∀ k : ℕ → ℕ, StrictMono k →
      ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P,
        Tendsto (fun j => prefixError T (X ω) (A ω) (k (l j))) atTop (𝓝 0)) :
    GridVariation P T X A :=
  (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (aemeasurable_prefixError (T := T) hx ha n).aestronglyMeasurable)).mpr h

/-- Only the terminal sum of squares of the residual needs to be small.
No moment bound is required on the limiting process. -/
theorem gridVariation_of_approximation [IsFiniteMeasure P] (hT : 0 < T)
    {Y B : ℕ → Ω → ℝ → ℝ}
    (hx : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (ha : ∀ t, AEMeasurable (fun ω => A ω t) P)
    (h : ∀ m, GridVariation P T (Y m) (B m))
    (hc : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun j => B j ω) (A ω) atTop (Icc 0 T))
    (he : ∀ k : ℕ → ℕ, StrictMono k →
      TendstoInMeasure P (fun j ω => qsum T (X ω - Y j ω) (k j) (k j+1))
        atTop (fun _ => 0)) : GridVariation P T X A := by
  refine gridVariation_of_subseq hx ha ?_
  intro k hk
  obtain ⟨l,hl,hg⟩ := diagonal_zero (F := fun m n ω => prefixError T (Y m ω) (B m ω) n) h hk
  obtain ⟨s,hs,hv⟩ := (he (k ∘ l) (hk.comp hl)).exists_seq_tendsto_ae
  refine ⟨l ∘ s,hl.comp hs,?_⟩
  filter_upwards [hg,hv,hc] with ω hg' hv' hc'
  let u := k ∘ l ∘ s
  have h1 := prefixError_iff.mp (hg'.comp hs.tendsto_atTop)
  have h2 : Tendsto (fun i => qsum T (Y (s i) ω) (u i) (u i+1)) atTop (𝓝 (A ω T)) := by
    have ht := (hc'.tendsto_at (right_mem_Icc.mpr hT.le)).comp hs.tendsto_atTop
    have hu := h1 (fun i => u i+1) fun _ => le_rfl
    change Tendsto (fun i => qsum T (Y (s i) ω) (u i) (u i+1) -
      B (s i) ω (itoNode T (u i) (u i+1))) atTop (𝓝 0) at hu
    simpa only [itoNode_last,comp_apply,sub_add_cancel,zero_add] using hu.add ht
  refine prefixError_iff.mpr ?_
  intro r hr
  let t := fun i => itoNode T (u i) (r i)
  have hd : Tendsto (fun i => B (s i) ω (t i) - A ω (t i)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hc' ε hε)]
      with i hi
    simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hi (t i) (itoNode_mem hT (hr i))
  have herr := small_error (T := T) (X := fun _ => X ω) (Y := fun i => Y (s i) ω)
    (k := u) hr hv' h2
  simpa only [t,u,comp_apply,zero_add,sub_add_sub_cancel] using
    (herr.add (h1 r hr)).add hd

end LevyIntegration.Ito
