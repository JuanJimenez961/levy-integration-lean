module

public import LevyIntegration.Regularity.Strategy
public import LevyIntegration.Regularity.Limit
import all LevyIntegration.Process.Integral

@[expose] public section

/-! # The right limit is a version of the original process -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Noise

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H G S T : Field d Ω} {I J : Ω → ℝ} {D : ξ.SimpleRule}
    {F : ℕ → Field d Ω} {K : ℕ → Ω → ℝ}

namespace SimpleRule

variable {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {V : ℕ → ℝ≥0 → Ω → ℝ}

open Regularity

omit m in
private theorem right_cut (H : Field d Ω) {s : ℝ≥0} {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop (𝓝 s)) (hs : ∀ i, s ≤ u i) (z : ST d × Ω) :
    Tendsto (fun n => (upTo (u n) H - upTo s H) z) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  by_cases h : z.1.1 ≤ (s:ℝ)
  · filter_upwards with n
    have h' := h.trans (NNReal.coe_le_coe.mpr (hs n))
    simp [upTo,indicator,h,h']
  filter_upwards [(NNReal.continuous_coe.continuousAt.tendsto.comp hu).eventually
    (gt_mem_nhds (lt_of_not_ge h))] with n hn
  simp [upTo,indicator,h,not_le.mpr (show (u n:ℝ) < z.1.1 from hn)]

/-- The values as elements of L⁰ are already right-continuous, prior to
selecting a pathwise version. -/
theorem IsProcess.right_in_measure (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    {s : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝[≥] s)) :
    TendstoInMeasure P (fun i => X (u i)) atTop (X s) := by
  obtain ⟨hu',hs⟩ := tendsto_nhdsWithin_iff.mp hu
  let t := s + 1
  have hst : s < t := lt_add_one _
  let v i := min t (max s (u i))
  have he : u =ᶠ[atTop] v := by
    filter_upwards [hs,hu'.eventually_lt_const hst] with i hi hit
    unfold v
    rw [max_eq_right (show s ≤ u i from hi),min_eq_right hit.le]
  have h1 (i) : s ≤ v i := le_min hst.le (le_max_left _ _)
  have h2 (i) : v i ≤ t := min_le_left _ _
  have hp i := hx.predictable.upTo (v i)
  have hm := (hx.value t).integrable.dominated hd (hx.predictable.upTo t)
    (fun i => (hp i).sub (hx.predictable.upTo s))
    (fun i z => abs_cutoff_sub_le t _ (h2 i) s (h1 i) H z) (right_cut H (hu'.congr' he) h1)
  have h := (hx.value s).tendsto_of_mean hd (hx.predictable.upTo s) hp
    (fun i => hx.value (v i)) hm
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [he] with i hi
  rw [hi]

theorem IsProcess.controlled (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, Controlled (fun s => X s ω) n := by
  refine ae_all_iff.mpr fun n => ?_
  have h (p q : ℚ) : ∀ᵐ ω ∂P, p < q → ∃ F G : ℕ → ℝ≥0 → ℝ,
      (∀ i, Tracks (fun s => X s ω) p q (MaximalInequality.sampleTimes n i) (F i) (G i)) ∧
        ¬ Tendsto (fun i => F i n) atTop atTop := by
    by_cases hpq : p < q
    · exact (hx.upcrossings hd hl ha (show (p:ℝ) < q by exact_mod_cast hpq) n).mono fun _ h' _ => h'
    exact ae_of_all _ fun _ h' => (hpq h').elim
  filter_upwards [hx.bounded_dense hd hl ha n,ae_all_iff.mpr fun p => ae_all_iff.mpr (h p)]
    with ω hb ht
  exact ⟨hb,ht⟩

theorem IsProcess.version_eq (hx : D.IsProcess H X) (hd : D.OrderContinuousOnSimple)
    (hl : D.Local) (ha : Adapted ξ.F X) (s : ℝ≥0) :
    X s =ᵐ[P] fun ω => version (fun t => X t ω) s := by
  have := right_neBot s
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[Ioi s ∩ points] s)
  have hu' : Tendsto u atTop (𝓝[≥] s) := hu.mono_right
    (nhdsWithin_mono s (inter_subset_left.trans Ioi_subset_Ici_self))
  obtain ⟨k,hk,h⟩ := (hx.right_in_measure hd hu').exists_seq_tendsto_ae
  filter_upwards [hx.controlled hd hl ha,h] with ω hc hω
  exact tendsto_nhds_unique hω ((right_limit hc s).comp (hu.comp hk.tendsto_atTop))

end SimpleRule
end LevyIntegration.Noise
