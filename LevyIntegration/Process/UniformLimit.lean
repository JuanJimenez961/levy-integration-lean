module

public import LevyIntegration.Process.Uniform
import all LevyIntegration.Process.Uniform

@[expose] public section

/-! # Almost sure locally uniform convergence to a specified process -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace LevyIntegration

/-- A single subsequence suffices on every closed bounded time interval.
The events are measured with outer probability, so no path regularity
or measurability of the supremum is required. -/
theorem exists_uniform_subseq_of_ucp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {V : ℕ → ℝ≥0 → Ω → ℝ}
    (hc : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n => P {ω | ∃ s ≤ t, ε < |V n s ω - X s ω|}) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      TendstoUniformlyOn (fun n s => V (k n) s ω) (fun s => X s ω) atTop (Iic t) := by
  let A (n i : ℕ) := {ω | ∃ s ≤ (n:ℝ≥0), (1/2:ℝ)^n < |V i s ω - X s ω|}
  have threshold (n : ℕ) : ∃ N, ∀ i ≥ N, P (A n i) ≤ (2⁻¹:ℝ≥0∞)^n := by
    have hpos : (0:ℝ≥0∞) < 2⁻¹ ^ n :=
      Ne.bot_lt (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num)))
    exact eventually_atTop.mp ((hc n _ (by positivity : 0 < (1/2:ℝ)^n)).eventually_le_const hpos)
  choose N hN using threshold
  obtain ⟨k,hk,hn⟩ := strict_dominating N
  have hs : (∑' n, P (A n (k n))) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
      (tsum_le_tsum fun n => hN n _ (hn n))
  refine ⟨k,hk,?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hω
  intro t
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  filter_upwards [hω, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t),
    ht.eventually_lt_const hε] with n h htn he
  intro s hs
  rw [dist_comm,Real.dist_eq]
  exact lt_of_le_of_lt (le_of_not_gt fun hi => h ⟨s,le_trans hs htn,hi⟩) he

end LevyIntegration
