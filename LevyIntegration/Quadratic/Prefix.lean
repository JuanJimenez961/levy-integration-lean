module

public import LevyIntegration.Ito.RawProbability
import all LevyIntegration.Process.Uniform

@[expose] public section

/-! # Convergence of quadratic sums uniformly over grid prefixes

A moving endpoint test avoids measurable choices of maximizing indices.
The diagonal lemma below works with a different approximation at each step.
-/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

def delta (T : ℝ) (X : ℝ → ℝ) (n i : ℕ) :=
  X (itoNode T n (i+1)) - X (itoNode T n i)

def qsum (T : ℝ) (X : ℝ → ℝ) (n r : ℕ) :=
  ∑ i ∈ Finset.range r, delta T X n i ^ 2

theorem qsum_nonneg (T : ℝ) (X : ℝ → ℝ) (n r : ℕ) : 0 ≤ qsum T X n r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qsum_mono (T : ℝ) (X : ℝ → ℝ) (n : ℕ) : Monotone (qsum T X n) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => sq_nonneg _)

def prefixError (T : ℝ) (X A : ℝ → ℝ) (n : ℕ) : ℝ :=
  ↑((Finset.range (n+2)).sup fun r => ‖qsum T X n r - A (itoNode T n r)‖₊)

/-- Quadratic sums converge at all grid nodes, in probability for the maximum error. -/
def GridVariation (P : Measure Ω) (T : ℝ) (X A : Ω → ℝ → ℝ) : Prop :=
  TendstoInMeasure P (fun n ω => prefixError T (X ω) (A ω) n) atTop (fun _ => 0)

theorem norm_le_prefixError (X A : ℝ → ℝ) (n : ℕ) {r : ℕ} (hr : r ≤ n+1) :
    ‖qsum T X n r - A (itoNode T n r)‖ ≤ prefixError T X A n := by
  rw [prefixError,← coe_nnNorm,NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i => ‖qsum T X n i - A (itoNode T n i)‖₊)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

theorem aemeasurable_sup_norm {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (f i) P) :
    AEMeasurable (fun ω => NNReal.toReal (s.sup fun i => ‖f i ω‖₊)) P := by
  classical
  apply measurable_coe_nnreal_real.comp_aemeasurable
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (hm i).nnNorm.max ih

theorem aemeasurable_prefixError {X A : Ω → ℝ → ℝ}
    (hx : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (ha : ∀ t, AEMeasurable (fun ω => A ω t) P) (n : ℕ) :
    AEMeasurable (fun ω => prefixError T (X ω) (A ω) n) P := by
  apply aemeasurable_sup_norm
  intro i
  unfold qsum delta
  fun_prop

/-- The endpoints in this equivalence may depend arbitrarily on the path. -/
theorem prefixError_iff {k : ℕ → ℕ} {X A : ℕ → ℝ → ℝ} :
    Tendsto (fun j => prefixError T (X j) (A j) (k j)) atTop (𝓝 0) ↔
    ∀ r : ℕ → ℕ, (∀ j, r j ≤ k j + 1) →
      Tendsto (fun j => qsum T (X j) (k j) (r j) - A j (itoNode T (k j) (r j)))
        atTop (𝓝 0) := by
  refine ⟨fun h r hr => squeeze_zero_norm (fun j => norm_le_prefixError _ _ _ (hr j)) h,
    fun h => ?_⟩
  choose r hr he using fun j => (Finset.range (k j + 2)).exists_mem_eq_sup
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun i => ‖qsum T (X j) (k j) i - A j (itoNode T (k j) i)‖₊)
  have ht := (h r (fun j => Nat.le_of_lt_succ (Finset.mem_range.mp (hr j)))).norm
  rw [norm_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp only [prefixError,he j,coe_nnNorm]

/-- Select indices along a prescribed subsequence, with almost sure convergence
of the diagonal. No uniform rate in the approximation parameter is required. -/
theorem diagonal_zero {F : ℕ → ℕ → Ω → ℝ}
    (h : ∀ m, TendstoInMeasure P (F m) atTop (fun _ => 0))
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P,
      Tendsto (fun j => F j (k (l j)) ω) atTop (𝓝 0) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let a := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hb (j : ℕ) : ∃ N, ∀ i ≥ N, P {ω | a j ≤ ‖F j (k i) ω‖} ≤ (2⁻¹:ℝ≥0∞)^j := by
    have hpos : (0:ℝ≥0∞) < 2⁻¹ ^ j := Ne.bot_lt
      (pow_ne_zero j (ENNReal.inv_ne_zero.mpr (by norm_num)))
    have hu := tendstoInMeasure_iff_norm.mp ((h j).comp hk.tendsto_atTop) (a j)
      (by unfold a; positivity)
    simp only [comp_apply,sub_zero] at hu
    exact eventually_atTop.mp (hu.eventually_le_const hpos)
  choose N hN using hb
  obtain ⟨l,hl,hn⟩ := strict_dominating N
  let S := fun j => {ω | a j ≤ ‖F j (k (l j)) ω‖}
  have hs : (∑' j, P (S j)) ≠ ∞ := ne_top_of_le_ne_top
    (by rw [ENNReal.tsum_geometric_two]; norm_num)
    (tsum_le_tsum (fun j => hN j _ (hn j)))
  refine ⟨l,hl,?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hω
  exact squeeze_zero_norm' (hω.mono fun i hi => (lt_of_not_ge hi).le) ht

end LevyIntegration.Ito
