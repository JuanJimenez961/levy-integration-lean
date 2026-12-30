module

public import LevyIntegration.Rules.Squares
public import LevyIntegration.Rules.Basis

@[expose] public section

/-! # Scalar characterization of the Daniell domain for order-continuous rules -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

/-- If no simple field approximates the absolute value to tolerance ε,
successive simple tests exhaust portions of the remaining pointwise
bound, each with an integral of capped mean strictly above ε. -/
private theorem large_tests {ε : ℝ≥0∞}
    (h : ∀ S, ξ.SimpleField S → ε < D.mean ((fun q => |H q|) - S)) :
    ∃ (F : ℕ → Field d Ω) (K : ℕ → Ω → ℝ),
      (∀ n, ξ.SimpleField (F n)) ∧ (∀ n, D.value (F n) (K n)) ∧
      (∀ n q, ∑ i ∈ Finset.range n, |F i q| ≤ |H q|) ∧
      ∀ n, ε < ∫⁻ ω, min 1 ‖K n ω‖ₑ ∂P := by
  let A := {S : Field d Ω // ξ.SimpleField S ∧ ∀ q, S q ≤ |H q|}
  have step (a : A) : ∃ (G : Field d Ω) (I : Ω → ℝ),
      ξ.SimpleField G ∧ D.value G I ∧ (∀ q, a.val q + |G q| ≤ |H q|) ∧
      ε < ∫⁻ ω, min 1 ‖I ω‖ₑ ∂P := by
    have hh := h a.val a.property.1
    simp only [mean,lt_iSup_iff] at hh
    obtain ⟨G,hg,hb,I,hi,he⟩ := hh
    refine ⟨G,I,hg,hi,fun q => ?_,he⟩
    have b := hb q
    rw [Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr (a.property.2 q))] at b
    exact (le_sub_iff_add_le'.mp b)
  choose G I hg hi hb he using step
  let next (a : A) : A :=
    ⟨a.val + (fun q => |G a q|),a.property.1.add (hg a).abs,hb a⟩
  let U : ℕ → A := Nat.rec (motive := fun _ => A)
    ⟨0,ξ.simpleField_zero,fun q => abs_nonneg _⟩ (fun _ a => next a)
  refine ⟨G ∘ U,I ∘ U,fun n => hg _,fun n => hi _,fun n q => ?_,fun n => he _⟩
  have hs : ∑ i ∈ Finset.range n, |G (U i) q| = (U n).val q := by
    induction n with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ n ih => rw [Finset.sum_range_succ,ih]; rfl
  exact hs.le.trans ((U n).property.2 q)

theorem OrderContinuousOnSimple.of_scaling (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) (ht : Tendsto (fun r : ℝ => D.mean (r • H)) (𝓝 0) (𝓝 0)) :
    D.DaniellIntegrable H := by
  let G := fun q => |H q|
  have ex (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ S, ξ.SimpleField S ∧ D.mean (G-S) ≤ ε := by
    by_contra! hn
    obtain ⟨F,K,hf,hk,hb,he⟩ := large_tests (H := H) (D := D) hn
    have h := hd.series_limit (fun n => (hf n).1)
      (fun n => D.extension_of_simple (hf n) (hk n)) hb ht
    obtain ⟨n,hn⟩ := (h.eventually_le_const hε).exists
    exact (he n).not_ge hn
  choose S hs he using fun n : ℕ => ex (n:ℝ≥0∞)⁻¹ (ENNReal.inv_pos.mpr (by simp))
  suffices hi : D.DaniellIntegrable G from
    hi.mono hd hp.abs hp (fun q => (abs_abs (H q)).symm.le)
  refine ⟨S,hs,?_⟩
  have hg : ξ.Predictable G := hp.abs
  simp only [fun n => D.outerMean_eq (hg.sub (hs n).1)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) he

theorem DaniellIntegrable.scaling (hi : D.DaniellIntegrable H)
    (hd : D.OrderContinuousOnSimple) (hp : ξ.Predictable H) :
    Tendsto (fun r : ℝ => D.mean (r • H)) (𝓝 0) (𝓝 0) := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun n => D.mean (r n • H)) atTop (𝓝 0) := by
    apply hi.dominated hd hp (fun n => hp.smul _)
    · intro n q
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (hr n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        unfold r
        exact (div_le_iff₀ (by positivity)).mpr (by simp))
    intro q
    simpa using ht.mul_const (H q)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (hm.eventually_le_const hε).exists
  have hu : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
    simpa using continuous_abs.tendsto (0:ℝ)
  filter_upwards [hu.eventually_le_const (hr n)] with x hx
  refine le_trans (D.mean_mono fun q => ?_) hn
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (hr n)]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The L⁰ scalar characterization. No adaptedness, locality or
semimartingale decomposition of the simple values is needed. -/
theorem OrderContinuousOnSimple.scaling_iff (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) :
    D.DaniellIntegrable H ↔ Tendsto (fun r : ℝ => D.mean (r • H)) (𝓝 0) (𝓝 0) :=
  ⟨fun hi => hi.scaling hd hp,hd.of_scaling hp⟩

theorem OrderContinuousOnSimple.outer_scaling_iff (hd : D.OrderContinuousOnSimple)
    (hp : ξ.Predictable H) :
    D.DaniellIntegrable H ↔ Tendsto (fun r : ℝ => D.outerMean (r • H)) (𝓝 0) (𝓝 0) := by
  simp only [fun r : ℝ => D.outerMean_eq (hp.smul r)]
  exact hd.scaling_iff hp

end SimpleRule

/-- The scalar characterization for the original Lévy outer mean. -/
theorem daniell_scaling_iff (hp : ξ.Predictable H) :
    ξ.DaniellIntegrable H ↔ Tendsto (fun r : ℝ => ξ.outerMean (r • H)) (𝓝 0) (𝓝 0) := by
  simp only [fun r : ℝ => outerMean_eq (hp.smul r)]
  change ξ.DaniellIntegrable H ↔ Tendsto (fun r : ℝ => ξ.levyRule.mean (r • H)) _ _
  rw [← ξ.levy_order_continuous.scaling_iff hp,ξ.levyRule.daniell_integrable_iff hp]
  simp only [levyRule_extension hp]
  exact ⟨fun hi => hi.exists_extension hp,fun ⟨_,hi⟩ => hi.integrable⟩

end LevyIntegration.Noise
