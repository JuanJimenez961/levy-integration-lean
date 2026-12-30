module

public import LevyIntegration.Quadratic.Intervals
public import LevyIntegration.Quadratic.Continuous

@[expose] public section

/-! # A finite family of scalar limits yields the raw matrix criterion -/

open MeasureTheory Set Filter Function
open scoped Topology NNReal ENNReal
noncomputable section
namespace LevyIntegration.Ito

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

variable {ι : Type*} [Fintype ι] {X : Ω → ℝ → ι → ℝ} {C : Ω → ContinuousBracket ι T}
    {A : ι → Ω → ℝ → ℝ} {D : ι → ι → Ω → ℝ → ℝ}

theorem rawCovariation_of_polarization (hT : 0 < T)
    (hm : ∀ t, Measurable (fun ω => X ω t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (X ω))
    (ha : ∀ i, GridVariation P T (fun ω t => X ω t i) (A i))
    (hd : ∀ i j, GridVariation P T (fun ω t => X ω t i + X ω t j) (D i j))
    (hp : ∀ᵐ ω ∂P, PolarizedClock (X ω) (C ω) (fun i => A i ω) (fun i j => D i j ω)) :
    RawCovariationInMeasure P X C := by
  refine ⟨hT,hm,hc,?_⟩
  let e : ι ⊕ (ι × ι) → ℕ → Ω → ℝ
    | .inl i => fun n ω => prefixError T (fun s => X ω s i) (A i ω) n
    | .inr (i,j) => fun n ω => prefixError T (fun s => X ω s i + X ω s j) (D i j ω) n
  have he : ∀ i, TendstoInMeasure P (e i) atTop (fun _ => 0) := by
    rintro (i|⟨i,j⟩)
    · exact ha i
    · exact hd i j
  let M := fun n ω => NNReal.toReal (Finset.univ.sup fun i => ‖e i n ω‖₊)
  have hM : TendstoInMeasure P M atTop (fun _ => 0) := by
    simpa only [sub_zero] using finite_max_inMeasure Finset.univ (fun i _ => he i)
  have hle (n : ℕ) (ω : Ω) (i) : e i n ω ≤ M n ω := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs,← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => ‖e j n ω‖₊) (Finset.mem_univ i))
  rw [tendstoInMeasure_iff_norm] at hM ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hM (ε/3) (by positivity)) (fun _ => bot_le) fun n => measure_mono_ae ?_
  filter_upwards [hp] with ω hω
  change ε ≤ ‖bracketError T (X ω) (C ω) n - 0‖ → ε/3 ≤ ‖M n ω - 0‖
  rw [sub_zero,sub_zero,Real.norm_of_nonneg (show 0 ≤ bracketError _ _ _ _ from
    NNReal.coe_nonneg _),Real.norm_of_nonneg (show 0 ≤ M n ω from NNReal.coe_nonneg _)]
  intro h
  have hb := hω.bracketError_le hT (show 0 ≤ M n ω from NNReal.coe_nonneg _)
    (fun i => hle n ω (.inl i)) (fun i j => hle n ω (.inr (i,j)))
  linarith

end LevyIntegration.Ito
