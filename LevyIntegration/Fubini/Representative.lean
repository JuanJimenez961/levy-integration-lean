module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Joint representatives of parameterized L² classes

The underlying L² space need not be separable. Select approximants
from a simple-function sequence at summably small errors for each
parameter. The resulting pointwise limit represents each section.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Fubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {μ : Measure β} {h : α → Lp ℝ 2 μ} {H : α → β → ℝ}

private theorem simple_joint (g : SimpleFunc α (Lp ℝ 2 μ)) :
    Measurable (fun p : α × β => g p.1 p.2) := by
  intro s hs
  have := g.finite_range.countable.to_subtype
  have he : (fun p : α × β => g p.1 p.2) ⁻¹' s =
      ⋃ x : range g, (g ⁻¹' {x.val}) ×ˢ ((⇑x.val) ⁻¹' s) := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨⟨g p.1,mem_range_self _⟩,rfl,hp⟩
    · intro hp
      obtain ⟨x,hx,hsx⟩ := mem_iUnion.mp hp
      change g p.1 = x.val at hx
      change g p.1 p.2 ∈ s
      rw [hx]
      exact hsx
  rw [he]
  exact MeasurableSet.iUnion fun x => (g.measurableSet_fiber x.val).prod
    ((Lp.stronglyMeasurable x.val).measurable hs)

private theorem approx (hh : StronglyMeasurable h) (ε : ℝ) (he : 0 < ε) :
    ∃ g : α → Lp ℝ 2 μ, Measurable (fun p : α × β => g p.1 p.2) ∧
      ∀ a, ‖g a - h a‖ ≤ ε := by
  classical
  have hp (a : α) : ∃ n, dist (hh.approx n a) (h a) < ε :=
    (Metric.tendsto_nhds.mp (hh.tendsto_approx a) ε he).exists
  refine ⟨fun a => hh.approx (Nat.find (hp a)) a,?_,fun a => ?_⟩
  · have hmeas (n : ℕ) : MeasurableSet {a | dist (hh.approx n a) (h a) < ε} :=
      measurableSet_lt ((hh.approx n).stronglyMeasurable.dist hh).measurable measurable_const
    exact Measurable.find (f := fun n (p : α × β) => hh.approx n p.1 p.2)
      (p := fun n p => dist (hh.approx n p.1) (h p.1) < ε)
      (fun n => simple_joint (hh.approx n)) (fun n => (hmeas n).preimage measurable_fst)
      (fun p => hp p.1)
  · simpa only [dist_eq_norm] using (Nat.find_spec (hp a)).le

theorem joint (hh : StronglyMeasurable h) :
    ∃ H : α → β → ℝ, Measurable (uncurry H) ∧ ∀ a, H a =ᵐ[μ] h a := by
  choose g hg he using fun n : ℕ => approx hh ((1/2)^n) (by positivity)
  refine ⟨fun a b => liminf (fun n => g n a b) atTop,Measurable.liminf hg,fun a => ?_⟩
  have hs : Summable (fun n => ‖g n a - h a‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => he n a)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum := (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
  simp_rw [Lp.eNorm_def] at hsum
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hsum,
    ae_all_iff.mpr fun n => Lp.coeFn_sub (g n a) (h a)] with b hb hsub
  apply Tendsto.liminf_eq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hb.tendsto_atTop_zero.congr (fun n => congrArg norm (hsub n))

theorem joint_ae (hh : AEStronglyMeasurable h ρ) :
    ∃ H : α → β → ℝ, Measurable (uncurry H) ∧ ∀ᵐ a ∂ρ, H a =ᵐ[μ] h a := by
  obtain ⟨G,hG,he⟩ := joint hh.stronglyMeasurable_mk
  refine ⟨G,hG,?_⟩
  filter_upwards [hh.ae_eq_mk] with a ha
  rw [ha]
  exact he a

end LevyIntegration.Fubini
