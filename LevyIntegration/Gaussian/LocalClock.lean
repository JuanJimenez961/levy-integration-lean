module

public import LevyIntegration.Gaussian.Carrier
public import LevyIntegration.Gaussian.Extension
public import LevyIntegration.Variance.Bracket
import all LevyIntegration.Variance.Bracket

@[expose] public section

/-! # Energy localization for Gaussian integrals

Stop at the first excess of cumulative energy above a given budget.
The removed region is a countable union of predictable rectangles.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.Noise.GaussianWhite

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {W : ξ.GaussianWhite} {H G : Field d Ω} {I J : Ω → ℝ}

def energyDensity (H : Field d Ω) (z : ST d × Ω) : ℝ≥0∞ := ‖H z‖ₑ ^ (2:ℝ)

def pathEnergy (H : Field d Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, energyDensity H (y,ω) ∂base d

def stopRegion (H : Field d Ω) (n : ℕ) : Set (ST d × Ω) :=
  {z | LevyIntegration.past (energyDensity H) z.1.1 z.2 ≤ n}

theorem measurable_pathEnergy (hp : ξ.Predictable H) : Measurable (pathEnergy H) :=
  (hp.measurable.eNorm.pow_const (2:ℝ)).lintegral_prod_left'

omit m in
private theorem density_eq (H : Field d Ω) : energyDensity H = squareWeight H := by
  funext z
  rw [energyDensity,squareWeight,ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem predictable_stopRegion (hp : ξ.Predictable H) (n : ℕ) :
    ξ.PredictableRegion (stopRegion H n) := by
  have h : Measurable (fun z : ST d × Ω => LevyIntegration.past (energyDensity H) z.1.1 z.2) := by
    rw [show (fun z : ST d × Ω => LevyIntegration.past (energyDensity H) z.1.1 z.2) =
      fun z => ⨆ r : ℚ, if (r:ℝ) < z.1.1 then LevyIntegration.past (energyDensity H) r z.2 else 0
      from funext fun _ => past_eq_iSup _ _ _]
    refine Measurable.iSup fun q => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const measurable_fst.fst
    · exact (measurable_past (hp.measurable.eNorm.pow_const (2:ℝ)) q).comp measurable_snd
  refine ⟨measurableSet_le h measurable_const,?_⟩
  rw [stopRegion,density_eq]
  exact (measurableSet_le (squareWeight_predictable hp)
    (measurable_const (a := (n : ℝ≥0∞)))).preimage measurable_fst

omit m in
theorem mem_stopRegion {ω : Ω} {n : ℕ} (he : pathEnergy H ω ≤ n) (y : ST d) :
    (y,ω) ∈ stopRegion H n :=
  (lintegral_mono' Measure.restrict_le_self le_rfl).trans he

theorem stopped_energy (hp : ξ.Predictable H) (he : ∀ᵐ ω ∂P, pathEnergy H ω ≠ ∞) (n : ℕ) :
    fieldEnergy ((stopRegion H n).indicator H) P ≠ ∞ := by
  let _ := ξ.isProbability
  have hb : ∀ᵐ ω ∂P, pathEnergy ((stopRegion H n).indicator H) ω ≤ (↑(n+1) : ℝ≥0∞) := by
    filter_upwards [he] with ω hω
    let A := stopRegion H n
    let B := {y | (y,ω) ∈ A}
    have hm : MeasurableSet B := (predictable_stopRegion hp n).measurable.preimage
      (measurable_id.prodMk measurable_const)
    have hs : B ⊆ {y | (y,ω) ∈ beforeLevel (energyDensity H) (n+1)} := by
      intro y hy
      apply (throughLevel_iff_beforeLevel (A := energyDensity H) (ω := ω) hω (n+1) y).mp
      exact (show LevyIntegration.past (energyDensity H) y.1 ω ≤ n from hy).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    refine le_trans ?_ ((lintegral_mono_set hs).trans (stopped_mass_all (energyDensity H) (n+1) ω))
    rw [← lintegral_indicator hm]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy : (y,ω) ∈ stopRegion H n
    · rw [indicator_of_mem (show y ∈ B from hy),energyDensity,indicator_of_mem hy]
      exact le_rfl
    · rw [indicator_of_notMem (show y ∉ B from hy),energyDensity,indicator_of_notMem hy]
      simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hb)
  simp

def excess (H : Field d Ω) (n : ℕ) (s : ℝ≥0) : Set Ω :=
  {ω | (n:ℝ≥0∞) < LevyIntegration.past (energyDensity H) s ω}

theorem measurable_excess (hp : ξ.Predictable H) (n : ℕ) (s : ℝ≥0) :
    MeasurableSet[ξ.F s] (excess H n s) := by
  rw [excess,density_eq]
  exact measurableSet_lt measurable_const (squareWeight_meas hp s)

def afterExcess (H : Field d Ω) (n : ℕ) (s : ℝ≥0) : Set (ST d × Ω) :=
  {z | (s:ℝ) < z.1.1 ∧ z.2 ∈ excess H n s}

theorem predictable_afterExcess (hp : ξ.Predictable H) (n : ℕ) (s : ℝ≥0) :
    ξ.PredictableRegion (afterExcess H n s) := by
  have he := measurable_excess hp n s
  refine ⟨(measurableSet_lt measurable_const measurable_fst.fst).inter
    ((ξ.F.le s _ he).preimage measurable_snd),?_⟩
  exact (measurableSet_predictable_Ioi_prod he).preimage measurable_fst

omit m in
theorem stopRegion_compl (H : Field d Ω) (n : ℕ) :
    (stopRegion H n)ᶜ = ⋃ q : ℚ, afterExcess H n (q:ℝ).toNNReal := by
  ext z
  simp only [stopRegion,mem_compl_iff,mem_ofPred_eq,not_le,mem_iUnion]
  constructor
  · intro h
    rw [past_eq_iSup,lt_iSup_iff] at h
    obtain ⟨q,hq⟩ := h
    split at hq
    · next hlt =>
      have hpos : 0 ≤ (q:ℝ) := by
        by_contra! hneg
        simp [LevyIntegration.past,window_eq,Ioo_eq_empty_of_le hneg.le] at hq
      exact ⟨q,by simpa only [afterExcess,excess,mem_ofPred_eq,Real.coe_toNNReal _ hpos]
        using And.intro hlt hq⟩
    · simp at hq
  · rintro ⟨q,hq⟩
    apply lt_of_lt_of_le hq.2
    unfold LevyIntegration.past window
    exact lintegral_mono_set fun _ h => lt_trans h hq.1

end LevyIntegration.Noise.GaussianWhite
