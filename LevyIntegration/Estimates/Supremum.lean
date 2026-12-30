module

public import LevyIntegration.Estimates.Doob
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.LeftRightLim

@[expose] public section

/-! # Maximal inequality on the entire closed time interval -/

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace LevyIntegration.MaximalInequality

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} {S : Finset ℝ≥0} {s t : ℝ≥0} {p : ℝ}

open TopologicalSpace

/-- The actual pathwise supremum including the endpoint. The value can be
infinite, and only almost everywhere right continuity is needed below. -/
def runningSup (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ r : Iic t, ‖X r ω‖ₑ

omit m in
theorem le_runningSup (X : ℝ≥0 → Ω → ℝ) (hs : s ≤ t) (ω : Ω) :
    ‖X s ω‖ₑ ≤ runningSup X t ω := le_iSup_of_le (⟨s,hs⟩ : Iic t) le_rfl

def sampleTimes (t : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  insert t (((Finset.range n).image (denseSeq ℝ≥0)).filter (· ≤ t))

theorem sampleTimes_le (t : ℝ≥0) (n : ℕ) : ∀ r ∈ sampleTimes t n, r ≤ t := by
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl|hr
  · exact le_rfl
  exact (Finset.mem_filter.mp hr).2

omit m in
theorem peak_le_runningSup (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (peak X (sampleTimes t n) ω) ≤ runningSup X t ω := by
  obtain ⟨r,hr,he⟩ := (sampleTimes t n).exists_mem_eq_sup
    ⟨t,Finset.mem_insert_self _ _⟩ (fun r => ‖X r ω‖₊)
  simpa only [peak,he,coe_nnNorm,ofReal_norm] using
    (le_runningSup X (sampleTimes_le t n r hr) ω)

omit m in
theorem le_peak {r : ℝ≥0} (X : ℝ≥0 → Ω → ℝ) (hr : r ∈ S) (ω : Ω) :
    ‖X r ω‖ₑ ≤ ENNReal.ofReal (peak X S ω) := by
  rw [← ofReal_norm,← coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun t => ‖X t ω‖₊) hr))

omit m in
theorem runningSup_eq {ω : Ω} (hr : IsRightContinuous (fun t => X t ω)) (t : ℝ≥0) :
    runningSup X t ω = ⨆ n, ENNReal.ofReal (peak X (sampleTimes t n) ω) := by
  refine le_antisymm (iSup_le ?_) (iSup_le fun n => peak_le_runningSup X t n ω)
  rintro ⟨r,hr'⟩
  change ‖X r ω‖ₑ ≤ _
  rcases eq_or_lt_of_le (show r ≤ t from hr') with rfl|h
  · exact le_iSup_of_le 0 (le_peak X (Finset.mem_insert_self _ _) ω)
  by_contra! he
  have hmem : {u : ℝ≥0 | (⨆ n, ENNReal.ofReal (peak X (sampleTimes t n) ω)) < ‖X u ω‖ₑ}
      ∈ 𝓝[>] r := (hr r).eNorm (lt_mem_nhds he)
  obtain ⟨c,hc,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hmem
  obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min h hc)
  have hm : denseSeq ℝ≥0 i ∈ sampleTimes t (i+1) :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_self i)),(lt_min_iff.mp hj).1.le⟩)
  have hlt : (⨆ n, ENNReal.ofReal (peak X (sampleTimes t n) ω)) < ‖X (denseSeq ℝ≥0 i) ω‖ₑ :=
    hs ⟨hi,(lt_min_iff.mp hj).2⟩
  exact hlt.not_ge (le_iSup_of_le (i+1) (le_peak X hm ω))

theorem runningSup_aemeasurable (ha : Adapted ℱ X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (t : ℝ≥0) :
    AEMeasurable (runningSup X t) P :=
  (Measurable.iSup (fun n => ((peak_measurable ha (sampleTimes_le t n)).mono
    (ℱ.le t) le_rfl).ennreal_ofReal)).aemeasurable.congr
      (hr.mono fun _ h => (runningSup_eq h t).symm)

theorem runningSup_moment (hp' : 0 < p) (ha : Adapted ℱ X)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) =
      ⨆ n, ∫⁻ ω, ENNReal.ofReal (peak X (sampleTimes t n) ω) ^ p ∂P := by
  let U := fun n ω => ENNReal.ofReal (peak X (sampleTimes t n) ω) ^ p
  have hu (n) : Measurable (U n) :=
    (((peak_measurable ha (sampleTimes_le t n)).mono
      (ℱ.le t) le_rfl).ennreal_ofReal).pow_const _
  have hmono : Monotone U := by
    intro n k hn ω
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (NNReal.coe_le_coe.mpr (Finset.sup_mono ?_))) hp'.le
    exact Finset.insert_subset_insert t (Finset.filter_subset_filter _
      (Finset.image_mono _ (Finset.range_mono hn)))
  have he : (fun ω => runningSup X t ω ^ p) =ᵐ[P] fun ω => ⨆ n, U n ω := by
    filter_upwards [hr] with ω hω
    rw [runningSup_eq hω,ENNReal.iSup_rpow_of_pos hp']
  rw [lintegral_congr_ae he,lintegral_iSup hu hmono]

theorem doob [IsFiniteMeasure P] (hp : 1 < p) (hm : Martingale X ℱ P)
    (h : ∀ r, MemLp (X r) (ENNReal.ofReal p) P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous (fun t => X t ω)) (t : ℝ≥0) :
    (∫⁻ ω, runningSup X t ω ^ p ∂P) ≤
      ENNReal.ofReal ((p/(p-1)) ^ p) * ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  rw [runningSup_moment (zero_lt_one.trans hp) hm.stronglyAdapted.adapted hr]
  exact iSup_le fun n => finite_doob_enn hp hm h (sampleTimes_le t n)

end LevyIntegration.MaximalInequality
