module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Almost sure locally uniform extraction

A sequence of processes Cauchy in probability for the supremum on
each finite interval admits a single subsequence converging uniformly
almost surely on all finite intervals. We use outer probability for
the exceptional sets, so no regularity of the paths is assumed.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section
namespace LevyIntegration

private theorem uniform_geometric_tail {T : Type*} (f : ℕ → T → ℝ) {S : Set T}
    (hb : ∀ᶠ j : ℕ in atTop, ∀ t ∈ S,
      |f j t - f (j+1) t| ≤ (1/2 : ℝ) ^ j) :
    TendstoUniformlyOn f (fun t => limUnder atTop (fun i => f i t)) atTop S := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have hr : (1/2 : ℝ) < 1 := by norm_num
  have hzero : Tendsto (fun j : ℕ => (1/2:ℝ)^j / (1 - 1/2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).div_const (1 - 1/2)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop N, hzero.eventually_lt_const hε] with j hj he
  intro t ht
  let g := fun i : ℕ => f i t
  have hgeo (i : ℕ) :
      dist (g (i+j)) (g (i+1+j)) ≤ (1/2:ℝ)^j * (1/2:ℝ)^i := by
    rw [Real.dist_eq, show i+1+j = i+j+1 by omega, mul_comm, ← pow_add]
    exact hN (i+j) (by omega) t ht
  have hc : CauchySeq g := (cauchySeq_shift j).mp
    (cauchySeq_of_le_geometric (f := fun i => g (i+j)) _ _ hr hgeo)
  have hh := dist_le_of_le_geometric_of_tendsto₀ (f := fun i => g (i+j)) _ _ hr hgeo
    ((tendsto_add_atTop_iff_nat j).mpr hc.tendsto_limUnder)
  rw [zero_add, dist_comm] at hh
  exact hh.trans_lt he

private theorem strict_dominating (N : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, N n ≤ k n := by
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0)
    (fun i j => max (j+1) (N (i+1)))
  refine ⟨k, strictMono_nat_of_lt_succ (fun i => ?_), ?_⟩
  · exact Nat.lt_of_succ_le (le_max_left (k i + 1) (N (i+1)))
  · rintro (_ | n)
    · exact le_rfl
    · exact le_max_right (k n + 1) (N (n+1))

/-- One subsequence works simultaneously on all bounded time intervals. -/
theorem exists_uniform_subseq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hc : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun ij : ℕ × ℕ => P {ω | ∃ t : ℝ≥0, t < n ∧
        ε < |X ij.1 t ω - X ij.2 t ω|}) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Y : ℝ≥0 → Ω → ℝ,
      ∀ᵐ ω ∂P, ∀ n : ℕ,
        TendstoUniformlyOn (fun j t => X (k j) t ω) (fun t => Y t ω) atTop (Iio (n:ℝ≥0)) := by
  let bad := fun n i j : ℕ => {ω | ∃ t : ℝ≥0, t < n ∧
    (1/2:ℝ)^n < |X i t ω - X j t ω|}
  have threshold (n : ℕ) : ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      P (bad n i j) ≤ (2⁻¹:ℝ≥0∞)^n := by
    have hpos : (0:ℝ≥0∞) < 2⁻¹ ^ n := Ne.bot_lt (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num)))
    obtain ⟨⟨a,b⟩,hab⟩ := eventually_atTop.mp
      ((hc n ((1/2:ℝ)^n) (by positivity)).eventually_le_const hpos)
    exact ⟨max a b, fun i j hi hj => hab (i,j)
      ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩⟩
  choose N hN using threshold
  obtain ⟨k,hk,hNk⟩ := strict_dominating N
  let A := fun n => bad n (k n) (k (n+1))
  have hA (n : ℕ) : P (A n) ≤ (2⁻¹:ℝ≥0∞)^n :=
    hN n _ _ (hNk n) ((hNk n).trans (hk.monotone n.le_succ))
  have hs : (∑' n, P (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num) (tsum_le_tsum hA)
  refine ⟨k, hk, fun t ω => limUnder atTop (fun i => X (k i) t ω), ?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hω
  intro n
  apply uniform_geometric_tail
  filter_upwards [hω, eventually_ge_atTop n] with j hj hn
  intro t ht
  exact le_of_not_gt fun h => hj ⟨t, lt_of_lt_of_le ht (Nat.cast_le.mpr hn), h⟩

/-- Uniform limits on every bounded interval preserve right continuity
and existence of left limits. -/
theorem cadlag_of_local_uniform (f : ℕ → ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ)
    (hf : ∀ j t, ContinuousWithinAt (f j) (Ici t) t ∧ ∃ l, Tendsto (f j) (𝓝[<] t) (𝓝 l))
    (hlim : ∀ n : ℕ, TendstoUniformlyOn f g atTop (Iio (n:ℝ≥0))) :
    ∀ t, ContinuousWithinAt g (Ici t) t ∧ ∃ l, Tendsto g (𝓝[<] t) (𝓝 l) := by
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hunif (s : Set ℝ≥0) : TendstoUniformlyOnFilter f g atTop (𝓝[s] t) :=
    (hlim n).tendstoUniformlyOnFilter.mono_right
      (nhdsWithin_le_nhds.trans (le_principal_iff.mpr (Iio_mem_nhds hn)))
  constructor
  · exact (hunif (Ici t)).tendsto_of_eventually_tendsto
      (Eventually.of_forall fun j => (hf j t).1) ((hlim n).tendsto_at hn)
  · rcases (𝓝[<] t).eq_or_neBot with hempty | hne
    · rw [hempty]
      exact ⟨0,tendsto_bot⟩
    choose L hL using fun j => (hf j t).2
    have hC : CauchySeq L := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hlim n) (ε/3) (by positivity))
      refine ⟨N, fun i hi j hj => ?_⟩
      refine lt_of_le_of_lt (le_of_tendsto ((hL i).dist (hL j)) (b := ε/3+ε/3) ?_)
        (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with x hx
      exact (dist_triangle_left _ _ (g x)).trans
        (add_le_add (hN i hi x hx).le (hN j hj x hx).le)
    exact ⟨_, (hunif (Iio t)).tendsto_of_eventually_tendsto
      (Eventually.of_forall hL) hC.tendsto_limUnder⟩

end LevyIntegration
