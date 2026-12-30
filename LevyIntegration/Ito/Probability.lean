module

public import LevyIntegration.Ito.Covariation

@[expose] public section

/-! # Itô's formula under convergence in probability of quadratic sums

Only finitely many weights are needed for a given test. Extracting a
common subsequence for these entries and for the unweighted diagonal
allows the exceptional sets to depend on the weights. No pathwise
convergence along the full sequence of grids is required.
-/

open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace LevyIntegration.Ito

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

private theorem common_subsequence [Fintype ι] {U : ι → ℕ → Ω → ℝ} {L : ι → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure P (U i) atTop (L i))
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, ∀ i,
      Tendsto (fun n => U i (k (l n)) ω) atTop (𝓝 (L i ω)) := by
  classical
  suffices ∀ s : Finset ι, ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, ∀ i ∈ s,
      Tendsto (fun n => U i (k (l n)) ω) atTop (𝓝 (L i ω)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,hl,hL⟩ := ih
    obtain ⟨m,hm,hM⟩ := ((h i).comp (hk.comp hl).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨l ∘ m,hl.comp hm,?_⟩
    filter_upwards [hL,hM] with ω hω hw
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hw
    · exact (hω j hj).comp hm.tendsto_atTop

variable [Fintype ι] {Y : Ω → ℝ → ι → ℝ} {B : Ω → ContinuousBracket ι T}
    {f : (ι → ℝ) → ℝ}

structure CovariationInMeasure (P : Measure Ω) (Y : Ω → ℝ → ι → ℝ)
    (B : Ω → ContinuousBracket ι T) : Prop where
  positive : 0 < T
  cadlag : ∀ᵐ ω ∂P, IsCadlag (Y ω)
  weighted_integrable : ∀ i j (w : (ι → ℝ) → ℝ), Continuous w → ∀ᵐ ω ∂P,
    IntegrableOn (fun s => w (leftLim (Y ω) s) * (B ω).density i j s) (Ioc 0 T) (B ω).clock
  quadratic_limit : ∀ i j (w : (ι → ℝ) → ℝ), Continuous w →
    TendstoInMeasure P (fun n ω => gridSum T (Y ω) (coordinateProduct i j w) n) atTop
      (fun ω => (B ω).weighted (Y ω) i j w + ∑' s, jumpValue T (Y ω) (coordinateProduct i j w) s)

variable [DecidableEq ι]

def itoDifference (T : ℝ) (Y : ℝ → ι → ℝ) (B : ContinuousBracket ι T) (f : (ι → ℝ) → ℝ) :=
  f (Y T) - f (Y 0) - B.contract Y (hessian f) / 2 - ∑' s, jumpValue T Y (nonlinear f) s

private theorem CovariationInMeasure.extract (h : CovariationInMeasure P Y B)
    (hf : ContDiff ℝ 2 f) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P,
      Summable (jumpValue T (Y ω) (nonlinear f)) ∧
      Tendsto (fun n => gradientSums T (Y ω) f (k (l n))) atTop
        (𝓝 (itoDifference T (Y ω) (B ω) f)) := by
  obtain ⟨l,hl,hd⟩ := common_subsequence
    (fun i : ι => h.quadratic_limit i i (fun _ => 1) continuous_const) hk
  let w := fun (p : ι × ι) x => hessian f x (Pi.single p.1 1) (Pi.single p.2 1)
  have hw (p) : Continuous (w p) :=
    ((continuous_hessian hf).clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨m,hm,hq⟩ := common_subsequence
    (fun p : ι × ι => h.quadratic_limit p.1 p.2 (w p) (hw p)) (hk.comp hl)
  refine ⟨l ∘ m,hl.comp hm,?_⟩
  filter_upwards [h.cadlag,hd,hq] with ω hc hd' hq'
  have he : EnergyAlong T (Y ω) (k ∘ l ∘ m) := by
    apply energyAlong_of_diagonal
    intro i
    have hb := ((hd' i).comp hm.tendsto_atTop).bddAbove_range
    have ha : coordinateProduct i i (fun _ => 1) =
        fun x y => (y i - x i) * (y i - x i) := by
      funext x y
      simp [coordinateProduct]
    rw [ha] at hb
    exact hb
  exact he.ito_limit (hk.comp (hl.comp hm)) h.positive hc hf (C := B ω)
    (fun i j => hq' (i,j))

/-- Existence of the linear integral as a probability limit, without a
prior assumption on convergence of the left sums. -/
theorem CovariationInMeasure.ito_limit [IsFiniteMeasure P]
    (h : CovariationInMeasure P Y B) (hf : ContDiff ℝ 2 f)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => gradientSums T (Y ω) f n) P) :
    TendstoInMeasure P (fun n ω => gradientSums T (Y ω) f n) atTop
      (fun ω => itoDifference T (Y ω) (B ω) f) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro k hk
  obtain ⟨l,hl,he⟩ := h.extract hf hk
  exact ⟨l,hl,he.mono fun _ hw => hw.2⟩

theorem CovariationInMeasure.ito (h : CovariationInMeasure P Y B) (hf : ContDiff ℝ 2 f)
    {I : Ω → ℝ} (hi : TendstoInMeasure P (fun n ω => gradientSums T (Y ω) f n) atTop I) :
    ∀ᵐ ω ∂P, HasSum (fun s : Ioc 0 T => f (Y ω s) - f (leftLim (Y ω) s) -
      fderiv ℝ f (leftLim (Y ω) s) (Y ω s - leftLim (Y ω) s))
      (f (Y ω T) - f (Y ω 0) - I ω - (B ω).contract (Y ω) (hessian f) / 2) := by
  obtain ⟨k,hk,hk'⟩ := hi.exists_seq_tendsto_ae
  obtain ⟨l,hl,he⟩ := h.extract hf hk
  filter_upwards [hk',he] with ω hw hω
  rw [tendsto_nhds_unique (hw.comp hl.tendsto_atTop) hω.2,itoDifference]
  convert hω.1.hasSum using 1
  · rfl
  · ring

omit [DecidableEq ι] in
theorem measurable_gradientSums (hm : ∀ t, Measurable (fun ω => Y ω t))
    (hf : ContDiff ℝ 2 f) (n : ℕ) :
    Measurable (fun ω => gradientSums T (Y ω) f n) := by
  have hd : Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
      fderiv ℝ f p.1 (p.2 - p.1)) :=
    ((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply
      (continuous_snd.sub continuous_fst)
  unfold gradientSums gridSum cellValue
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact hd.measurable.comp ((hm (itoNode T n i)).prodMk (hm (itoNode T n (i+1))))

theorem CovariationInMeasure.exists_ito [IsFiniteMeasure P]
    (h : CovariationInMeasure P Y B) (hm : ∀ t, Measurable (fun ω => Y ω t))
    (hf : ContDiff ℝ 2 f) :
    ∃ I : Ω → ℝ, TendstoInMeasure P (fun n ω => gradientSums T (Y ω) f n) atTop I ∧
      ∀ᵐ ω ∂P, HasSum (fun s : Ioc 0 T => f (Y ω s) - f (leftLim (Y ω) s) -
        fderiv ℝ f (leftLim (Y ω) s) (Y ω s - leftLim (Y ω) s))
        (f (Y ω T) - f (Y ω 0) - I ω - (B ω).contract (Y ω) (hessian f) / 2) := by
  have hi := h.ito_limit hf (fun n => (measurable_gradientSums hm hf n).aestronglyMeasurable)
  exact ⟨_,hi,h.ito hf hi⟩

end LevyIntegration.Ito
